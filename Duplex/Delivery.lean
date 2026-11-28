import Duplex.Values
import Duplex.ReplayService

namespace Duplex.Delivery

def destinationReady (i : Inputs) (lane : Bool) := if lane then i.t1 else i.t0
def destinationRetry (i : Inputs) (lane : Bool) := if lane then i.retry1 else i.retry0
def destinationValid (pins : Pins) (lane : Bool) := if lane then pins.v1 else pins.v0
def destinationWord (pins : Pins) (lane : Bool) := if lane then pins.w1 else pins.w0

/-- Monitor only the top-level subscriber pins. Each word appears once for each
    valid/ready handshake, including words retransmitted after an explicit retry. -/
def transfers (edge : State → Inputs → State × Pins) (s : State) (lane : Bool) :
    List Inputs → List Store.Word
  | [] => []
  | i :: rest =>
    let result := edge s i
    let tail := transfers edge result.1 lane rest
    if destinationValid result.2 lane = 1 ∧ destinationReady i lane = 1 then
      destinationWord result.2 lane :: tail else tail

def readyEdges (lane : Bool) : List Inputs → Nat
  | [] => 0
  | i :: tail => if destinationReady i lane = 1 then readyEdges lane tail + 1 else readyEdges lane tail

private theorem suffix (im : Store.Image) (k : Nat) (bound : k < 130) :
    (words im).drop k = Store.word im k :: (words im).drop (k+1) := by
  have ix : k < (words im).length := by simpa [words] using bound
  rw [List.drop_eq_getElem_cons ix]
  simp [words]

private theorem pos_bound (s : Ctrl.State) (lane : Bool) (ok : Ctrl.legal s) :
    Ctrl.pos s lane ≤ 129 := by
  cases lane
  · exact ok.2.1.1
  · exact ok.2.2.1.1

/-- A pending subscriber receives exactly its original stored suffix in the next
    130-position ready edges. Capture and the other subscriber may act arbitrarily. -/
theorem delivered_suffix (s : State) (lane : Bool) (traffic : List Inputs)
    (ok : Ctrl.legal (controlOf s))
    (live : Ctrl.occupied (Ctrl.pending (controlOf s) lane) (Ctrl.rd (controlOf s) lane) = 1)
    (ordinary : ∀ i ∈ traffic, i.rst = 0 ∧ destinationRetry i lane = 0)
    (enough : 130 ≤ (Ctrl.pos (controlOf s) lane).toNat + readyEdges lane traffic) :
    let k := (Ctrl.pos (controlOf s) lane).toNat
    (transfers step s lane traffic).take (130 - k) =
      (words (slot s (Ctrl.rd (controlOf s) lane))).drop k := by
  dsimp only
  induction traffic generalizing s with
  | nil =>
    have lt : (Ctrl.pos (controlOf s) lane).toNat < 130 :=
      (by decide : ∀ p : BitVec 8, p ≤ 129 → p.toNat < 130) _ (pos_bound _ lane ok)
    simp only [readyEdges, Nat.add_zero] at enough
    omega
  | cons i rest ih =>
    let n := (step s i).1
    let ctrl := controlOf s
    let p := Ctrl.pos ctrl lane
    let im := slot s (Ctrl.rd ctrl lane)
    obtain ⟨reset, noRetry⟩ := ordinary i (by simp)
    have nextOrd := fun j (h : j ∈ rest) => ordinary j (List.mem_cons_of_mem _ h)
    obtain ⟨validity, retirement, _, advance, _⟩ := Ctrl.reader_motion ctrl (command s i) lane ok reset
    have offered : Ctrl.valid (outcome s i) lane = 1 := validity.mpr ⟨live, noRetry⟩
    have wireValid : destinationValid (step s i).2 lane = 1 := offered
    have wireWord : destinationWord (step s i).2 lane = Store.word im p.toNat := by
      change (if lane then (step s i).2.w1 else (step s i).2.w0) = _
      rw [pin_word, ite_eq_left offered]
      rfl
    have limit : p.toNat < 130 :=
      (by decide : ∀ x : BitVec 8, x ≤ 129 → x.toNat < 130) _ (pos_bound ctrl lane ok)
    have okNext : Ctrl.legal (controlOf n) := Ctrl.legal_next ctrl (command s i) ok
    by_cases pop : Ctrl.retire (outcome s i) lane = 1
    · obtain ⟨_, taken, last⟩ := retirement.mp pop
      change destinationReady i lane = 1 at taken
      change p = 129 at last
      have allGone : (words im).drop 130 = [] := by
        apply List.drop_eq_nil_iff.mpr
        simp [words]
      change (transfers step s lane (i :: rest)).take (130-p.toNat) = (words im).drop p.toNat
      rw [transfers, ite_eq_left ⟨wireValid,taken⟩, wireWord, last]
      change [Store.word im 129] = (words im).drop 129
      rw [suffix im 129 (by decide), allGone]
    · have noRestart : ¬(Ctrl.retryIn (command s i) lane = 1 ∨ Ctrl.retire (outcome s i) lane = 1) := by
        refine fun h => h.elim (fun v => ?_) pop
        change destinationRetry i lane = 1 at v
        rw [noRetry] at v; contradiction
      have move : Ctrl.pos (controlOf n) lane =
          (if destinationReady i lane = 1 then p+1 else p) := by
        change Ctrl.pos (outcome s i).next lane = _
        change Ctrl.pos (outcome s i).next lane =
          (if Ctrl.retryIn (command s i) lane = 1 ∨ Ctrl.retire (outcome s i) lane = 1 then 0 else
           if Ctrl.valid (outcome s i) lane = 1 ∧ destinationReady i lane = 1 then p+1 else p) at advance
        rw [advance, ite_eq_right noRestart]
        simp only [offered, true_and]
      have intact : slot n (Ctrl.rd (controlOf n) lane) = im :=
        front_holds s i lane ok reset live pop
      have liveNext : Ctrl.occupied (Ctrl.pending (controlOf n) lane) (Ctrl.rd (controlOf n) lane) = 1 :=
        Ctrl.live_after ctrl (command s i) lane ok reset live pop
      by_cases send : destinationReady i lane = 1
      · have notLast : p ≠ 129 := fun h => pop (retirement.mpr ⟨offered,send,h⟩)
        have plus := (by decide : ∀ x : BitVec 8, x ≤ 129 → x ≠ 129 →
            (x+1).toNat = x.toNat+1) _ (pos_bound ctrl lane ok) notLast
        rw [ite_eq_left send] at move
        have pn : (Ctrl.pos (controlOf n) lane).toNat = p.toNat+1 := by rw [move, plus]
        have room : 130 ≤ (Ctrl.pos (controlOf n) lane).toNat + readyEdges lane rest := by
          change 130 ≤ p.toNat + readyEdges lane (i :: rest) at enough
          simp only [readyEdges, ite_eq_left send] at enough
          rw [pn]; omega
        have tail := ih n okNext liveNext nextOrd room
        rw [intact, pn] at tail
        change (transfers step s lane (i :: rest)).take (130-p.toNat) = (words im).drop p.toNat
        rw [transfers, ite_eq_left ⟨wireValid,send⟩, wireWord, suffix im p.toNat limit]
        have count : 130-p.toNat = (130-(p.toNat+1))+1 := by omega
        rw [count, List.take_succ_cons]
        exact congrArg (List.cons (Store.word im p.toNat)) tail
      · rw [ite_eq_right send] at move
        have room : 130 ≤ (Ctrl.pos (controlOf n) lane).toNat + readyEdges lane rest := by
          rw [move]
          simpa only [readyEdges, ite_eq_right send] using enough
        have tail := ih n okNext liveNext nextOrd room
        rw [intact, move] at tail
        change (transfers step s lane (i :: rest)).take (130-p.toNat) = (words im).drop p.toNat
        rw [transfers, ite_eq_right (fun h => send h.2)]
        exact tail

/-- Retrying on any pending position suppresses this edge's transfer and replays
    the very same frame from word zero, even when ready and retry are asserted together. -/
theorem retry_replays_frame (s : State) (lane : Bool) (i : Inputs) (traffic : List Inputs)
    (ok : Ctrl.legal (controlOf s))
    (live : Ctrl.occupied (Ctrl.pending (controlOf s) lane) (Ctrl.rd (controlOf s) lane) = 1)
    (run : i.rst = 0) (retry : destinationRetry i lane = 1)
    (ordinary : ∀ j ∈ traffic, j.rst = 0 ∧ destinationRetry j lane = 0)
    (enough : 130 ≤ readyEdges lane traffic) :
    (transfers step s lane (i :: traffic)).take 130 = words (slot s (Ctrl.rd (controlOf s) lane)) := by
  let n := (step s i).1
  obtain ⟨validity, retirement, _, move, _⟩ := Ctrl.reader_motion (controlOf s) (command s i) lane ok run
  have muted : Ctrl.valid (outcome s i) lane ≠ 1 := by
    intro presenting
    have zero := (validity.mp presenting).2
    change destinationRetry i lane = 0 at zero
    rw [retry] at zero; contradiction
  have stay : Ctrl.retire (outcome s i) lane ≠ 1 := fun h => muted (retirement.mp h).1
  have atHeader : Ctrl.pos (controlOf n) lane = 0 := by
    change Ctrl.pos (outcome s i).next lane = 0
    change Ctrl.pos (outcome s i).next lane =
      (if destinationRetry i lane = 1 ∨ Ctrl.retire (outcome s i) lane = 1 then 0 else _) at move
    rw [move, ite_eq_left (Or.inl retry)]
  have holds := front_holds s i lane ok run live stay
  have nextLegal : Ctrl.legal (controlOf n) := Ctrl.legal_next _ (command s i) ok
  have nextHot : Ctrl.occupied (Ctrl.pending (controlOf n) lane) (Ctrl.rd (controlOf n) lane) = 1 :=
    Ctrl.live_after _ (command s i) lane ok run live stay
  have budget : 130 ≤ (Ctrl.pos (controlOf n) lane).toNat + readyEdges lane traffic := by
    rw [atHeader]; simpa using enough
  have packet := delivered_suffix n lane traffic nextLegal nextHot ordinary budget
  dsimp only at packet
  rw [atHeader] at packet
  have body : (transfers step n lane traffic).take 130 = words (slot n (Ctrl.rd (controlOf n) lane)) := by
    simpa using packet
  rw [transfers, ite_eq_right (fun h => muted h.1)]
  exact body.trans (congrArg words holds)

end Duplex.Delivery
