import Duplex.Values

namespace Duplex

def firstWords (image : Store.Image) (n : Nat) := (List.range n).map (Store.word image)
def assembled (s : State) := firstWords (slot s s.wr) s.fill.toNat
def accepted (s : State) (i : Inputs) : List Store.Word := if (outcome s i).take = 1 then [pairWord s i] else []

private theorem append_word (im : Store.Image) (data : Store.Word) (k : Nat) (bound : k < 130) :
    firstWords (Store.write im data 0 1 k) (k + 1) = firstWords im k ++ [data] := by
  simp only [firstWords, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have newAt := Store.word_write im data 0 1 k k bound
  have oldPart : (List.range k).map (Store.word (Store.write im data 0 1 k)) =
      (List.range k).map (Store.word im) := by
    apply List.map_congr_left
    intro j mem
    have lt := List.mem_range.mp mem
    rw [Store.word_write _ _ _ _ _ _ (by omega), Store.cell, ite_eq_right (by decide),
      ite_eq_right (fun h => (by omega : k ≠ j) h.2)]
  rw [oldPart, newAt]
  simp [Store.cell]

/-- On each edge, complete newly published packet words followed by the new partial prefix
    equal the pre-edge prefix with exactly the accepted source word appended. -/
theorem assembly_edge (s : State) (i : Inputs) (ok : Ctrl.legal (controlOf s)) (run : i.rst = 0) :
    ((published s i).map words).flatten ++ assembled (step s i).1 = assembled s ++ accepted s i := by
  let o := outcome s i
  obtain ⟨_, close, move, count⟩ := Ctrl.publication_motion (controlOf s) (command s i) ok run
  change o.publish = 1 ↔ o.take = 1 ∧ s.fill = 129 at close
  change (step s i).1.wr = (if o.publish = 1 then ~~~s.wr else s.wr) at move
  change (step s i).1.fill = (if o.publish = 1 then 0 else if o.take = 1 then s.fill + 1 else s.fill) at count
  have stored : slot (step s i).1 s.wr = Store.write (slot s s.wr) (pairWord s i) 0 o.take s.fill.toNat := by
    rw [slot_edge, ite_eq_left rfl, run]
  by_cases pub : o.publish = 1
  · obtain ⟨take, last⟩ := close.mp pub
    rw [ite_eq_left pub] at count
    change ((Ctrl.marks o.publish s.wr).map (slot (step s i).1) |>.map words).flatten ++
      firstWords (slot (step s i).1 (step s i).1.wr) (step s i).1.fill.toNat =
      firstWords (slot s s.wr) s.fill.toNat ++ (if o.take = 1 then [pairWord s i] else [])
    simp only [Ctrl.marks, pub, take, count, ite_true, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    change words (slot (step s i).1 s.wr) ++ [] = _
    rw [List.append_nil, stored, take, last]
    exact append_word _ _ 129 (by decide)
  · rw [ite_eq_right pub] at move count
    change ((Ctrl.marks o.publish s.wr).map (slot (step s i).1) |>.map words).flatten ++
      firstWords (slot (step s i).1 (step s i).1.wr) (step s i).1.fill.toNat =
      firstWords (slot s s.wr) s.fill.toNat ++ (if o.take = 1 then [pairWord s i] else [])
    simp only [Ctrl.marks, ite_eq_right pub, List.map_nil, List.flatten_nil, List.nil_append, move, count, stored]
    by_cases take : o.take = 1
    · have pre : s.fill ≠ 129 := fun e => pub (close.mpr ⟨take,e⟩)
      have small : ∀ x : BitVec 8, x ≤ 129 → x ≠ 129 → (x+1).toNat = x.toNat + 1 ∧ x.toNat < 130 := by decide
      obtain ⟨inc, bound⟩ := small s.fill ok.1 pre
      simp only [take, ite_true, inc]
      exact append_word _ _ _ bound
    · have zero := (by decide : ∀ b : BitVec 1, b ≠ 1 → b = 0) _ take
      rw [ite_eq_right take, ite_eq_right take, zero, Store.no_write, List.append_nil]

def queuedWords (s : State) (lane : Bool) := ((queued s lane).map words).flatten
def retiredWords (s : State) (i : Inputs) (lane : Bool) := ((retired s i lane).map words).flatten

theorem content_edge (s : State) (i : Inputs) (lane : Bool) (ok : Ctrl.legal (controlOf s)) (run : i.rst = 0) :
    retiredWords s i lane ++ (queuedWords (step s i).1 lane ++ assembled (step s i).1) =
      queuedWords s lane ++ (assembled s ++ accepted s i) := by
  have eq := congrArg (fun xs => (xs.map words).flatten) (value_edge s i lane ok run)
  simp only [List.map_append, List.flatten_append] at eq
  change retiredWords s i lane ++ queuedWords (step s i).1 lane =
    queuedWords s lane ++ ((published s i).map words).flatten at eq
  rw [← List.append_assoc, eq, List.append_assoc, assembly_edge s i ok run]

def wordLog (s : State) (lane : Bool) : List Inputs → List Store.Word × List Store.Word
  | [] => ([],[])
  | i :: rest =>
    let tail := wordLog (step s i).1 lane rest
    (retiredWords s i lane ++ tail.1, accepted s i ++ tail.2)

/-- Exact conservation of source-stream content for each reader, even with interleaved
    retry, stalls, non-simultaneous retirements, and immediate reuse of the retired slot. -/
theorem stream_conservation (s : State) (traffic : List Inputs) (lane : Bool) (ok : Ctrl.legal (controlOf s))
    (run : ∀ i ∈ traffic, i.rst = 0) :
    (wordLog s lane traffic).1 ++ (queuedWords (after s traffic) lane ++ assembled (after s traffic)) =
      queuedWords s lane ++ (assembled s ++ (wordLog s lane traffic).2) := by
  induction traffic generalizing s with
  | nil => simp [after, wordLog]
  | cons i tail ih =>
    have legal : Ctrl.legal (controlOf (step s i).1) := by
      rw [control_edge]
      exact Ctrl.legal_next _ _ ok
    have hist := ih (step s i).1 legal fun j hj => run j (List.mem_cons_of_mem _ hj)
    have head := content_edge s i lane ok (run i (by simp))
    simp only [wordLog, after]
    rw [List.append_assoc, hist, ← List.append_assoc (assembled _), ← List.append_assoc (queuedWords _ _),
      ← List.append_assoc, head]
    simp only [List.append_assoc]

end Duplex
