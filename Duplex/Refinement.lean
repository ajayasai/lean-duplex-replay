import Duplex.Wiring
import Duplex.ControlRTL
import Duplex.StoreProof
import Photon.Refinement
import Duplex.Assembly

namespace Duplex

theorem controller_function : Net.dr_control = controlPorts := by
  funext rst sv t0 t1 retry0 retry1 wr r0 r1 fill p0 p1 q0 q1
  exact control_refines ⟨wr,r0,r1,fill,p0,p1,q0,q1⟩ ⟨rst,sv,t0,t1,retry0,retry1⟩

/-- This is the concrete function extracted from both stateful acquisition instances,
    every D input of the replay store and scheduler, and all 131 output-pin bits. -/
theorem edge_refines (s : State) (i : Inputs) : Net.duplex_replay s i = step s i := by
  simpa only [Net.duplex_replay, Photon.machine_refines, controller_function, Store.store_refines]
    using wiring_refines s i

theorem machine_refines : Net.duplex_replay = step := by funext; apply edge_refines

def observe (edge : State → Inputs → State × Pins) (s : State) : List Inputs → State × List Pins
  | [] => (s,[])
  | i :: rest =>
    let (next, pins) := edge s i
    let (final, more) := observe edge next rest
    (final, pins :: more)

/-- Arbitrary 30,123-bit starting state and any finite input stream. -/
theorem trace_refines (s : State) (traffic : List Inputs) :
    observe Net.duplex_replay s traffic = observe step s traffic := by rw [machine_refines]

theorem final_state (s : State) (traffic : List Inputs) : (observe Net.duplex_replay s traffic).1 = after s traffic := by
  rw [trace_refines]
  induction traffic generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

theorem reset_edge (s : State) (i : Inputs) (reset : i.rst = 1) :
    Net.duplex_replay s i = (initial, ⟨0,0,0,0,0⟩) := by
  have clear (p : Photon.State) (u : Photon.Inputs) (on : u.rst = 1) :
      Photon.step p u = (Photon.initial, ⟨0,0,0⟩) := by
    rw [← Photon.edge_refines]
    exact Photon.recovery_edge p u (Or.inl (by rw [on]; decide))
  have a : captureA s i = (Photon.initial, ⟨0,0,0⟩) := clear _ _ reset
  have b : captureB s i = (Photon.initial, ⟨0,0,0⟩) := clear _ _ reset
  have c : outcome s i = ⟨0,0,0,0,0,0,0,Ctrl.initial⟩ :=
    Ctrl.flush_recovers _ _ (Or.inl reset)
  rw [edge_refines]
  simp only [step, a, b, c, Store.step, reset, Store.reset_write, Ctrl.initial, initial]
  rfl

end Duplex
