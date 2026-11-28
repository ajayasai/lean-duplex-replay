import Duplex.Spec
import Duplex.Extracted

namespace Duplex

def flattenControl (ctrl : Ctrl.State → Ctrl.Input → Ctrl.Out) (rst sv t0 t1 retry0 retry1 wr r0 r1 fill p0 p1 q0 q1) :=
  (ctrl ⟨wr,r0,r1,fill,p0,p1,q0,q1⟩ ⟨rst,sv,t0,t1,retry0,retry1⟩).ports

abbrev controlPorts := flattenControl Ctrl.step

/-- Treat submodules as arbitrary functions, so the connection proof cannot rely on a
    particular core ignoring an incorrectly connected input. -/
theorem binding_refines (source : Photon.State → Photon.Inputs → Photon.State × Photon.Pins)
    (ctrl : Ctrl.State → Ctrl.Input → Ctrl.Out)
    (mem : Store.Image → Store.Image → Store.Word → BitVec 1 → BitVec 1 → BitVec 1 →
      BitVec 8 → BitVec 1 → BitVec 8 → BitVec 1 → BitVec 8 → Store.Image × Store.Image × Store.Word × Store.Word)
    (s : State) (i : Inputs) :
    Net.link_duplex_replay source (flattenControl ctrl) mem s i =
    let room := (ctrl (controlOf s) (ctrlInput i 0)).ready
    let a := source s.a {inputA s i with out_ready := room}
    let b := source s.b {inputB s i with out_ready := room}
    let o := ctrl (controlOf s) (ctrlInput i a.2.out_valid)
    let c := o.next
    let m := mem s.slot0 s.slot1 (a.2.out_word ++ b.2.out_word) i.rst o.take s.wr s.fill s.r0 s.p0 s.r1 s.p1
    (⟨a.1,b.1,c.wr,c.r0,c.r1,c.fill,c.p0,c.p1,c.q0,c.q1,m.1,m.2.1⟩,
      ⟨a.2.in_ready,o.v0,o.v1,if o.v0 = 1 then m.2.2.1 else 0,if o.v1 = 1 then m.2.2.2 else 0⟩) := by rfl

/-- Check the actual hierarchical port bindings, the rising-edge D inputs and the output masks. -/
theorem wiring_refines (s : State) (i : Inputs) :
    Net.link_duplex_replay Photon.step controlPorts Store.step s i = step s i :=
  binding_refines Photon.step Ctrl.step Store.step s i

end Duplex
