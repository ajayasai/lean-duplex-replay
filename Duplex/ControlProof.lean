import Duplex.Control
import Photon.Checked

namespace Duplex.Ctrl

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

local macro "control_bits" : tactic => `(tactic|
  (simp only [step, legal, laneLegal, active, mask, occupied, offered, releases, remaining,
    progress, initial, rd, pos, pending, valid, retire, readyIn, retryIn] at * <;> bv_checked))

theorem ready_independent (s : State) (i : Input) :
    (step s { i with sv := 0 }).ready = (step s i).ready := rfl

theorem initial_legal : legal initial := by unfold legal laneLegal initial; decide

theorem legal_next (s : State) (i : Input) (ok : legal s) : legal (step s i).next := by
  control_bits

theorem legal_after (s : State) (traffic : List Input) (ok : legal s) : legal (after s traffic) := by
  induction traffic generalizing s with
  | nil => exact ok
  | cons i rest ih => exact ih _ (legal_next s i ok)

theorem flush_recovers (s : State) (i : Input)
    (bad : i.rst = 1 ∨ s.fill > 129 ∨ s.p0 > 129 ∨ s.p1 > 129) :
    step s i = ⟨0,0,0,0,0,0,0,initial⟩ := by
  have h : active s i = false := by control_bits
  simp [step, h, offered, releases]

theorem publication_motion (s : State) (i : Input) (ok : legal s) (run : i.rst = 0) :
    let o := step s i
    (o.take = 1 ↔ o.ready = 1 ∧ i.sv = 1) ∧
    (o.publish = 1 ↔ o.take = 1 ∧ s.fill = 129) ∧
    o.next.wr = (if o.publish = 1 then ~~~s.wr else s.wr) ∧
    o.next.fill = (if o.publish = 1 then 0 else if o.take = 1 then s.fill + 1 else s.fill) := by
  control_bits

/-- Cycle contract of one subscriber; all fields of the other subscriber are arbitrary. -/
theorem reader_motion (s : State) (i : Input) (lane : Bool) (ok : legal s) (run : i.rst = 0) :
    let o := step s i
    (valid o lane = 1 ↔ occupied (pending s lane) (rd s lane) = 1 ∧ retryIn i lane = 0) ∧
    (retire o lane = 1 ↔ valid o lane = 1 ∧ readyIn i lane = 1 ∧ pos s lane = 129) ∧
    rd o.next lane = (if retire o lane = 1 then ~~~(rd s lane) else rd s lane) ∧
    pos o.next lane = (if retryIn i lane = 1 ∨ retire o lane = 1 then 0 else
      if valid o lane = 1 ∧ readyIn i lane = 1 then pos s lane + 1 else pos s lane) ∧
    pending o.next lane = remaining (pending s lane) (rd s lane) (retire o lane == 1) |||
      (if o.publish = 1 then mask s.wr else 0) := by
  cases lane <;> control_bits

theorem writer_isolation (s : State) (i : Input) (lane : Bool) (id : BitVec 1)
    (live : occupied (pending s lane) id = 1)
    (survives : ¬(retire (step s i) lane = 1 ∧ rd s lane = id))
    (writeNow : (step s i).take = 1) : s.wr ≠ id := by
  cases lane <;> control_bits

private theorem list_room (r : BitVec 1) (q : BitVec 2) :
    (queue r q).length < 2 ↔ q ≠ 3 := by decide +revert

/-- Room exists after both heads have had the opportunity to release their references. -/
theorem admission (s : State) (i : Input) (ok : legal s) (run : i.rst = 0) :
    let o := step s i
    o.ready = 1 ↔ ((waiting s false).length < 2 ∨ o.retire0 = 1) ∧
      ((waiting s true).length < 2 ∨ o.retire1 = 1) := by
  simp only [waiting, list_room]
  control_bits

theorem queue_contains (s : State) (lane : Bool) (id : BitVec 1) (ok : legal s) :
    id ∈ waiting s lane ↔ occupied (pending s lane) id = 1 := by
  have h : ∀ r : BitVec 1, ∀ q : BitVec 2, ∀ id : BitVec 1,
      (q = 0 ∨ q = mask r ∨ q = 3) →
      (id ∈ queue r q ↔ occupied q id = 1) := by decide
  have shape : pending s lane = 0 ∨ pending s lane = mask (rd s lane) ∨ pending s lane = 3 := by
    cases lane <;> control_bits
  exact h _ _ _ shape

theorem queue_front (s : State) (lane : Bool) (ok : legal s) (nonempty : pending s lane ≠ 0) :
    (waiting s lane).head? = some (rd s lane) ∧ occupied (pending s lane) (rd s lane) = 1 := by
  have h : ∀ r : BitVec 1, ∀ q : BitVec 2, (q = mask r ∨ q = 3) →
      (queue r q).head? = some r ∧ occupied q r = 1 := by decide
  apply h
  cases lane <;> control_bits

private theorem queue_splits (w r : BitVec 1) (q : BitVec 2) (push pull : BitVec 1)
    (shape : q = 0 ∧ w = r ∨ q = mask r ∧ w ≠ r ∨ q = 3 ∧ w = r)
    (pop : pull = 1 → occupied q r = 1)
    (room : push = 1 → occupied (remaining q r (pull == 1)) w = 0) :
    marks pull r ++ queue (if pull = 1 then ~~~r else r)
        (remaining q r (pull == 1) ||| (if push = 1 then mask w else 0)) =
      queue r q ++ marks push w := by decide +revert

theorem edge_fifo (s : State) (i : Input) (lane : Bool) (ok : legal s) (run : i.rst = 0) :
    let o := step s i
    marks (retire o lane) (rd s lane) ++ waiting o.next lane =
      waiting s lane ++ marks o.publish s.wr := by
  let o := step s i
  obtain ⟨_, _, rdNext, _, qNext⟩ := reader_motion s i lane ok run
  change marks (retire o lane) (rd s lane) ++ queue (rd o.next lane) (pending o.next lane) =
    queue (rd s lane) (pending s lane) ++ marks o.publish s.wr
  rw [rdNext, qNext]
  apply queue_splits
  all_goals cases lane <;> (try dsimp only [o] at *) <;> control_bits

/-- For either subscriber, complete retirements and still-pending slots form exactly
    the initially pending FIFO followed by every publication, even with arbitrary retries. -/
theorem ordered_slots (s : State) (lane : Bool) (traffic : List Input) (ok : legal s)
    (run : ∀ i ∈ traffic, i.rst = 0) :
    let log := eventLog s lane traffic
    log.1 ++ log.2.1 = waiting s lane ++ log.2.2 := by
  induction traffic generalizing s with
  | nil => simp [eventLog]
  | cons i rest ih =>
    let o := step s i
    let t := eventLog o.next lane rest
    have one := edge_fifo s i lane ok (run i (by simp))
    change marks (retire o lane) (rd s lane) ++ waiting o.next lane =
      waiting s lane ++ marks o.publish s.wr at one
    have tail : t.1 ++ t.2.1 = waiting o.next lane ++ t.2.2 :=
      ih _ (legal_next s i ok) (fun j mem => run j (List.mem_cons_of_mem _ mem))
    change (marks (retire o lane) (rd s lane) ++ t.1) ++ t.2.1 =
      waiting s lane ++ (marks o.publish s.wr ++ t.2.2)
    rw [List.append_assoc, tail, ← List.append_assoc, one, List.append_assoc]

/-- Addresses accepted since the most recent reset, retry or retirement, in wire order. -/
def attemptStep (s : State) (i : Input) (lane : Bool) (seen : List Nat) : List Nat :=
  let o := step s i
  if i.rst = 1 ∨ retryIn i lane = 1 ∨ retire o lane = 1 then []
  else if valid o lane = 1 ∧ readyIn i lane = 1 then seen ++ [(pos s lane).toNat] else seen

def attemptLog (s : State) (lane : Bool) (seen : List Nat) : List Input → List Nat
  | [] => seen
  | i :: rest => attemptLog (step s i).next lane (attemptStep s i lane seen) rest

private theorem attempt_edge (s : State) (i : Input) (lane : Bool) (ok : legal s) :
    attemptStep s i lane (List.range (pos s lane).toNat) = List.range (pos (step s i).next lane).toNat := by
  by_cases reset : i.rst = 1
  · rw [attemptStep, ite_eq_left (Or.inl reset), flush_recovers s i (Or.inl reset)]
    cases lane <;> rfl
  · have run : i.rst = 0 := (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ reset
    have nextPos := (reader_motion s i lane ok run).2.2.2.1
    change pos (step s i).next lane = _ at nextPos
    rw [attemptStep, nextPos]
    by_cases restart : retryIn i lane = 1 ∨ retire (step s i) lane = 1
    · rw [ite_eq_left (Or.inr restart), ite_eq_left restart]; rfl
    · rw [ite_eq_right (fun h => h.elim reset restart), ite_eq_right restart]
      split
      next sent =>
        have bounded : pos s lane < 129 := by
          cases lane <;> control_bits
        have advance := (by decide : ∀ p : BitVec 8, p < 129 → (p+1).toNat = p.toNat + 1) _ bounded
        rw [advance, List.range_succ]
      next stalled => rfl

theorem attempt_trace (s : State) (lane : Bool) (traffic : List Input) (ok : legal s) :
    attemptLog s lane (List.range (pos s lane).toNat) traffic =
      List.range (pos (after s traffic) lane).toNat := by
  induction traffic generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change attemptLog (step s i).next lane (attemptStep s i lane _) rest =
      List.range (pos (after (step s i).next rest) lane).toNat
    rw [attempt_edge _ _ _ ok]
    exact ih _ (legal_next s i ok)

/-- A trailer may release a slot only after precisely the 130 words of its current
    attempt have transferred in sequence. Earlier abandoned attempts do not count. -/
theorem retirement_complete (lane : Bool) (traffic : List Input) (i : Input)
    (done_ : retire (step (after initial traffic) i) lane = 1) :
    attemptLog initial lane [] traffic ++ [(pos (after initial traffic) lane).toNat] =
      List.range 130 := by
  let s := after initial traffic
  have p : pos s lane = 129 := by
    change retire (step s i) lane = 1 at done_
    cases lane <;> control_bits
  have h : attemptLog initial lane [] traffic = List.range (pos s lane).toNat := by
    have e : (List.range (pos initial lane).toNat) = [] := by cases lane <;> rfl
    simpa only [e] using attempt_trace initial lane traffic initial_legal
  change attemptLog initial lane [] traffic ++ [(pos s lane).toNat] = _
  rw [h, p]
  exact List.range_succ.symm

end Duplex.Ctrl
