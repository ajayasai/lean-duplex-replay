import Duplex.Spec
import Duplex.ControlProof

namespace Duplex

def slot (s : State) (id : BitVec 1) : Store.Image := Store.select s.slot0 s.slot1 id

def words (im : Store.Image) := (List.range 130).map (Store.word im)

theorem pin_word (s : State) (i : Inputs) (lane : Bool) :
    (if lane then (step s i).2.w1 else (step s i).2.w0) =
    if Ctrl.valid (outcome s i) lane = 1 then
      Store.read (slot s (Ctrl.rd (controlOf s) lane)) (Ctrl.pos (controlOf s) lane) else 0 := by
  cases lane <;> rfl

private theorem store_rule (a b : Store.Image) (d : Store.Word) (rst we wr id : BitVec 1)
    (idx : BitVec 8) (r0 : BitVec 1) (p0 : BitVec 8) (r1 : BitVec 1) (p1 : BitVec 8) :
    let m := Store.step a b d rst we wr idx r0 p0 r1 p1
    Store.select m.1 m.2.1 id = Store.write (Store.select a b id) d rst (if wr = id then we else 0) idx.toNat := by
  have bs : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bs wr with h|h <;> subst wr <;> rcases bs id with h|h <;> subst id <;> rfl

theorem slot_edge (s : State) (i : Inputs) (id : BitVec 1) :
    slot (step s i).1 id = Store.write (slot s id) (pairWord s i) i.rst
      (if s.wr = id then (outcome s i).take else 0) s.fill.toNat :=
  store_rule s.slot0 s.slot1 (pairWord s i) i.rst (outcome s i).take s.wr id s.fill s.r0 s.p0 s.r1 s.p1

theorem slot_held (s : State) (i : Inputs) (lane : Bool) (id : BitVec 1)
    (run : i.rst = 0) (live : Ctrl.occupied (Ctrl.pending (controlOf s) lane) id = 1)
    (stay : ¬(Ctrl.retire (outcome s i) lane = 1 ∧ Ctrl.rd (controlOf s) lane = id)) :
    slot (step s i).1 id = slot s id := by
  have disjoint := Ctrl.writer_isolation (controlOf s) (command s i) lane id live stay
  have off : (if s.wr = id then (outcome s i).take else 0) = 0 := by
    by_cases wr : s.wr = id
    · have nt : (outcome s i).take ≠ 1 := fun h => disjoint h wr
      rw [ite_eq_left wr]
      exact (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ nt
    · rw [ite_eq_right wr]
  rw [slot_edge, off, run, Store.no_write]

theorem front_holds (s : State) (i : Inputs) (lane : Bool) (ok : Ctrl.legal (controlOf s))
    (run : i.rst = 0) (hot : Ctrl.occupied (Ctrl.pending (controlOf s) lane) (Ctrl.rd (controlOf s) lane) = 1)
    (stay : Ctrl.retire (outcome s i) lane ≠ 1) :
    slot (step s i).1 (Ctrl.rd (controlOf (step s i).1) lane) = slot s (Ctrl.rd (controlOf s) lane) := by
  have rd := (Ctrl.reader_motion (controlOf s) (command s i) lane ok run).2.2.1
  change Ctrl.rd (outcome s i).next lane = (if Ctrl.retire (outcome s i) lane = 1 then _ else _) at rd
  rw [control_edge, rd, ite_eq_right stay]
  exact slot_held s i lane _ run hot (fun h => stay h.1)

def queued (s : State) (lane : Bool) := (Ctrl.waiting (controlOf s) lane).map (slot s)
def retired (s : State) (i : Inputs) (lane : Bool) :=
  (Ctrl.marks (Ctrl.retire (outcome s i) lane) (Ctrl.rd (controlOf s) lane)).map (slot s)
def published (s : State) (i : Inputs) :=
  (Ctrl.marks (outcome s i).publish s.wr).map (slot (step s i).1)

private def survivors (r : BitVec 1) (q : BitVec 2) (ret : BitVec 1) :=
  if ret = 1 then (Ctrl.queue r q).drop 1 else Ctrl.queue r q

private theorem split_waiting (r : BitVec 1) (q : BitVec 2) (ret : BitVec 1)
    (nonempty : ret = 1 → q ≠ 0) :
    Ctrl.marks ret r ++ survivors r q ret = Ctrl.queue r q ∧
    ∀ id ∈ survivors r q ret, id ∈ Ctrl.queue r q ∧ ¬(ret = 1 ∧ r = id) := by decide +revert

/-- FIFO conservation covers the data bits of surviving slots, including immediate reuse. -/
theorem value_edge (s : State) (i : Inputs) (lane : Bool) (ok : Ctrl.legal (controlOf s)) (run : i.rst = 0) :
    retired s i lane ++ queued (step s i).1 lane = queued s lane ++ published s i := by
  let c := controlOf s
  let o := outcome s i
  let rd := Ctrl.rd c lane
  let q := Ctrl.pending c lane
  let ret := Ctrl.retire o lane
  let keep := survivors rd q ret
  have canRet : ret = 1 → q ≠ 0 := by
    intro h empty
    have m := Ctrl.reader_motion c (command s i) lane ok run
    have occupied := (m.1.mp ((m.2.1.mp h).1)).1
    change Ctrl.occupied q rd = 1 at occupied
    rw [empty] at occupied
    exact (by decide : ∀ x : BitVec 1, Ctrl.occupied 0 x ≠ 1) _ occupied
  obtain ⟨parts, survive⟩ := split_waiting rd q ret canRet
  have flow := Ctrl.edge_fifo c (command s i) lane ok run
  change Ctrl.marks ret rd ++ Ctrl.waiting o.next lane = Ctrl.queue rd q ++ Ctrl.marks o.publish s.wr at flow
  rw [← parts, List.append_assoc] at flow
  have order := List.append_cancel_left flow
  have stable : keep.map (slot (step s i).1) = keep.map (slot s) := by
    apply List.map_congr_left
    intro id mem
    obtain ⟨live, stay⟩ := survive id mem
    exact slot_held s i lane id run ((Ctrl.queue_contains c lane id ok).mp live) stay
  change (Ctrl.marks ret rd).map (slot s) ++ (Ctrl.waiting (controlOf (step s i).1) lane).map (slot (step s i).1) =
    (Ctrl.queue rd q).map (slot s) ++ (Ctrl.marks o.publish s.wr).map (slot (step s i).1)
  rw [control_edge, order, List.map_append, stable, ← List.append_assoc, ← List.map_append, parts]

end Duplex
