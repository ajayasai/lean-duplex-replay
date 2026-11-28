import Photon.Types

namespace Duplex

structure State where
  a : Photon.State
  b : Photon.State
  wr : BitVec 1
  r0 : BitVec 1
  r1 : BitVec 1
  fill : BitVec 8
  p0 : BitVec 8
  p1 : BitVec 8
  q0 : BitVec 2
  q1 : BitVec 2
  slot0 : BitVec 8320
  slot1 : BitVec 8320
  deriving DecidableEq

structure Inputs where
  rst : BitVec 1
  in_valid : BitVec 1
  cut : BitVec 1
  a_v0 : BitVec 1
  a_v1 : BitVec 1
  a_m0 : BitVec 4
  a_m1 : BitVec 4
  a_pairs : BitVec 16
  a_lags : BitVec 8
  b_v0 : BitVec 1
  b_v1 : BitVec 1
  b_m0 : BitVec 4
  b_m1 : BitVec 4
  b_pairs : BitVec 16
  b_lags : BitVec 8
  t0 : BitVec 1
  t1 : BitVec 1
  retry0 : BitVec 1
  retry1 : BitVec 1
  deriving DecidableEq

structure Pins where
  in_ready : BitVec 1
  v0 : BitVec 1
  v1 : BitVec 1
  w0 : BitVec 64
  w1 : BitVec 64
  deriving DecidableEq

def initial : State := ⟨Photon.initial, Photon.initial, 0,0,0,0,0,0,0,0,0,0⟩

end Duplex
