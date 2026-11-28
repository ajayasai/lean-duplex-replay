import Photon.Types
import Photon.Tile
import Photon.Protocol

namespace Photon

def ringOf (s : State) : Ring.State := ⟨s.wr_q, s.rd_q, s.count_q, s.pos_q⟩

def ringCtl (s : State) (i : Inputs) : RingResult :=
  ringStep i.rst i.in_valid i.cut i.out_ready s.wr_q s.rd_q s.count_q s.pos_q

abbrev flushing (s : State) (i : Inputs) : Prop :=
  i.rst ≠ 0 ∨ s.wr_q = 3 ∨ s.rd_q = 3 ∨ s.count_q = 3 ∨ s.pos_q > 129

def bank (s : State) (k : BitVec 2) : Image :=
  if k = 1 then s.b_q else if k = 2 then s.c_q else s.a_q

def frameMeta (s : State) (k : BitVec 2) : BitVec 28 :=
  if k = 1 then s.meta1_q else if k = 2 then s.meta2_q else s.meta0_q

def readBin (p : Image) (n : Nat) := p.extractLsb' (17*n) 17
def imageAt (p : Image) (k : Nat) := p.extractLsb' (272*k) 272
def packImage (f : Nat → BitVec 272) : Image := f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

def ticksAfter (t : BitVec 16) (v0 v1 : BitVec 1) : BitVec 16 :=
  (binAdd (0#1 ++ t) v0 v1).extractLsb' 0 16

def streamWord (s : State) : BitVec 32 :=
  let index := s.pos_q.extractLsb' 0 7 - 1
  formatWord s.pos_q (frameMeta s s.rd_q) (readBin (bank s s.rd_q) index.toNat) s.crc_q

def updateTile (s : State) (i : Inputs) (k : Nat) : TileResult :=
  let r := ringCtl s i
  let past := (historyStep s.hist_q i.v0 i.v1 i.m0 i.m1).1
  tileStep (imageAt s.a_q k) (imageAt s.b_q k) (imageAt s.c_q k) s.wr_q
    (Ring.next r).wr r.2.2.1 (Ring.didSeal r) i.v0 i.v1 i.m0 i.m1
    (s.hist_q.extractLsb' (4*k) 4) (past.extractLsb' (4*k) 4) s.pairs_q (s.lags_q.extractLsb' k 1)

def closingMeta (s : State) (i : Inputs) := s.epoch_q ++ ticksAfter s.ticks_q i.v0 i.v1

def nextMeta (s : State) (i : Inputs) (k : BitVec 2) (old : BitVec 28) : BitVec 28 :=
  if flushing s i then 0 else
  if Ring.didSeal (ringCtl s i) = 1 ∧ s.wr_q = k then closingMeta s i else old

/-- The capture and streaming ports sample old-state pins together on the rising edge. -/
def step (s : State) (i : Inputs) : State × Pins :=
  let r := ringCtl s i
  let accept := r.2.2.1
  let closing := Ring.didSeal r
  let pop := Ring.didPop r
  let slots := updateTile s i
  let next : State := {
    a_q := if flushing s i then 0 else packImage (fun k => (slots k).1)
    b_q := if flushing s i then 0 else packImage (fun k => (slots k).2.1)
    c_q := if flushing s i then 0 else packImage (fun k => (slots k).2.2)
    wr_q := (Ring.next r).wr, rd_q := (Ring.next r).rd
    count_q := (Ring.next r).count, pos_q := (Ring.next r).pos
    crc_q := if flushing s i then 0xffff else if pop = 1 then 0xffff else
      if r.2.1 = 1 ∧ i.out_ready = 1 then crcStep s.crc_q (streamWord s) else s.crc_q
    epoch_q := if flushing s i then 0 else if closing = 1 then s.epoch_q + 1 else s.epoch_q
    ticks_q := if flushing s i then 0 else if closing = 1 then 0 else
      if accept = 1 then ticksAfter s.ticks_q i.v0 i.v1 else s.ticks_q
    pairs_q := if flushing s i then 0xffff else if closing = 1 then i.next_pairs else s.pairs_q
    lags_q := if flushing s i then 0xff else if closing = 1 then i.next_lags else s.lags_q
    hist_q := if flushing s i then 0 else if closing = 1 then 0 else
      if accept = 1 then (historyStep s.hist_q i.v0 i.v1 i.m0 i.m1).2 else s.hist_q
    meta0_q := nextMeta s i 0 s.meta0_q
    meta1_q := nextMeta s i 1 s.meta1_q
    meta2_q := nextMeta s i 2 s.meta2_q }
  (next, ⟨r.1, r.2.1, if r.2.1 = 1 then streamWord s else 0⟩)

end Photon
