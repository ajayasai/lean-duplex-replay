import Duplex.Extracted
import Duplex.Control
import Photon.Checked

namespace Duplex

set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

/-- Equivalence of all fifteen outputs of the actual elaborated scheduler, for every
    encoding of its inputs and state, including invalid positions and pending masks. -/
theorem control_refines (s : Ctrl.State) (i : Ctrl.Input) :
    Net.dr_control i.rst i.sv i.t0 i.t1 i.retry0 i.retry1 s.wr s.r0 s.r1 s.fill s.p0 s.p1 s.q0 s.q1 =
      (Ctrl.step s i).ports := by
  simp only [Net.dr_control, Ctrl.step, Ctrl.active, Ctrl.offered, Ctrl.releases, Ctrl.remaining,
    Ctrl.progress, Ctrl.initial, Ctrl.occupied, Ctrl.mask, Ctrl.Out.ports, Prod.mk.injEq]
  bv_checked

end Duplex
