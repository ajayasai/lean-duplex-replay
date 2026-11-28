import Duplex.Spec
import Duplex.Extracted

namespace Duplex

def controlPorts (rst sv t0 t1 retry0 retry1 wr r0 r1 fill p0 p1 q0 q1) :=
  (Ctrl.step ⟨wr,r0,r1,fill,p0,p1,q0,q1⟩ ⟨rst,sv,t0,t1,retry0,retry1⟩).ports

/-- Check the actual hierarchical port bindings, the rising-edge D inputs and the output masks. -/
theorem wiring_refines (s : State) (i : Inputs) :
    Net.link_duplex_replay Photon.step controlPorts Store.step s i = step s i := by rfl

end Duplex
