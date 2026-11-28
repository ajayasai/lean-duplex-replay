import Duplex.Types
import Duplex.Control
import Duplex.Store
import Photon.Spec

namespace Duplex

def controlOf (s : State) : Ctrl.State := ⟨s.wr,s.r0,s.r1,s.fill,s.p0,s.p1,s.q0,s.q1⟩
def ctrlInput (i : Inputs) (sv : BitVec 1) : Ctrl.Input := ⟨i.rst,sv,i.t0,i.t1,i.retry0,i.retry1⟩
def admission (s : State) (i : Inputs) := (Ctrl.step (controlOf s) (ctrlInput i 0)).ready

def inputA (s : State) (i : Inputs) : Photon.Inputs :=
  ⟨i.rst,i.in_valid,i.cut,i.a_v0,i.a_v1,i.a_m0,i.a_m1,i.a_pairs,i.a_lags,admission s i⟩
def inputB (s : State) (i : Inputs) : Photon.Inputs :=
  ⟨i.rst,i.in_valid,i.cut,i.b_v0,i.b_v1,i.b_m0,i.b_m1,i.b_pairs,i.b_lags,admission s i⟩
def captureA (s : State) (i : Inputs) := Photon.step s.a (inputA s i)
def captureB (s : State) (i : Inputs) := Photon.step s.b (inputB s i)
def command (s : State) (i : Inputs) := ctrlInput i (captureA s i).2.out_valid
def outcome (s : State) (i : Inputs) := Ctrl.step (controlOf s) (command s i)
def pairWord (s : State) (i : Inputs) := (captureA s i).2.out_word ++ (captureB s i).2.out_word

/-- The writer, the two receivers, and the two acquisition planes all observe old state. -/
def step (s : State) (i : Inputs) : State × Pins :=
  let o := outcome s i
  let c := o.next
  let m := Store.step s.slot0 s.slot1 (pairWord s i) i.rst o.take s.wr s.fill s.r0 s.p0 s.r1 s.p1
  (⟨(captureA s i).1,(captureB s i).1,c.wr,c.r0,c.r1,c.fill,c.p0,c.p1,c.q0,c.q1,m.1,m.2.1⟩,
   ⟨(captureA s i).2.in_ready,o.v0,o.v1,if o.v0 = 1 then m.2.2.1 else 0,
    if o.v1 = 1 then m.2.2.2 else 0⟩)

theorem control_edge (s : State) (i : Inputs) : controlOf (step s i).1 = (outcome s i).next := rfl

def after (s : State) : List Inputs → State
  | [] => s
  | i :: tail => after (step s i).1 tail

end Duplex
