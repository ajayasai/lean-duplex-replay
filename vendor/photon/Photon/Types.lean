namespace Photon

abbrev Image := BitVec 2176

structure State where
  a_q : Image
  b_q : Image
  c_q : Image
  wr_q : BitVec 2
  rd_q : BitVec 2
  count_q : BitVec 2
  pos_q : BitVec 8
  crc_q : BitVec 16
  epoch_q : BitVec 12
  ticks_q : BitVec 16
  pairs_q : BitVec 16
  lags_q : BitVec 8
  hist_q : BitVec 32
  meta0_q : BitVec 28
  meta1_q : BitVec 28
  meta2_q : BitVec 28
  deriving DecidableEq, Repr

structure Inputs where
  rst : BitVec 1
  in_valid : BitVec 1
  cut : BitVec 1
  v0 : BitVec 1
  v1 : BitVec 1
  m0 : BitVec 4
  m1 : BitVec 4
  next_pairs : BitVec 16
  next_lags : BitVec 8
  out_ready : BitVec 1
  deriving DecidableEq, Repr

structure Pins where
  in_ready : BitVec 1
  out_valid : BitVec 1
  out_word : BitVec 32
  deriving DecidableEq, Repr

def initial : State :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0xffff, 0, 0, 0xffff, 0xff, 0, 0, 0, 0⟩

end Photon
