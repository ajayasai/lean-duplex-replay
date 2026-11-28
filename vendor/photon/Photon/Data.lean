import Std

namespace Photon

/-- Most recent sample occupies bits 3:0. There are eight retained sample ticks. -/
def pushHistory (old : BitVec 32) (mask : BitVec 4) : BitVec 32 :=
  old.extractLsb' 0 28 ++ mask

def historyStep (history : BitVec 32) (v0 v1 : BitVec 1) (m0 m1 : BitVec 4) :
    BitVec 32 × BitVec 32 :=
  let middle := if v0 = 1 then pushHistory history m0 else history
  (middle, if v1 = 1 then pushHistory middle m1 else middle)

/-- The second event observes the preceding valid first event; omitted lanes consume no time. -/
theorem accepted_history (history : BitVec 32) (v0 v1 : BitVec 1) (m0 m1 : BitVec 4) :
    let first := if v0 = 1 then [m0] else []
    let second := if v1 = 1 then [m1] else []
    historyStep history v0 v1 m0 m1 =
      (first.foldl pushHistory history, (first ++ second).foldl pushHistory history) := by
  by_cases a : v0 = 1 <;> by_cases b : v1 = 1 <;>
    simp only [historyStep, a, b, ite_true, ite_false, List.nil_append, List.cons_append,
      List.foldl_nil, List.foldl_cons]

theorem latest_mask (h : BitVec 32) (m : BitVec 4) :
    (pushHistory h m).extractLsb' 0 4 = m := BitVec.extractLsb'_append_eq_right

/-- Unsigned 17-bit arithmetic can represent every candidate count up to 65,537. -/
def binTotal (old : BitVec 17) (h0 h1 : BitVec 1) : BitVec 17 :=
  (old.extractLsb' 0 16).setWidth 17 + h0.setWidth 17 + h1.setWidth 17

def binAdd (old : BitVec 17) (h0 h1 : BitVec 1) : BitVec 17 :=
  let total := binTotal old h0 h1
  if total > 65535 then 131071 else old.extractLsb' 16 1 ++ total.setWidth 16

/-- Clear on bank reuse has priority, including from an arbitrary invalid controller state. -/
def bankWord (k : BitVec 2) (old : BitVec 17) (wr next_wr : BitVec 2)
    (take sealNow h0 h1 : BitVec 1) : BitVec 17 :=
  if sealNow = 1 ∧ next_wr = k then 0
  else if take = 1 ∧ wr = k then binAdd old h0 h1 else old

def binStep (a b c : BitVec 17) (wr next_wr : BitVec 2) (take sealNow hit0 hit1 : BitVec 1) :
    BitVec 17 × BitVec 17 × BitVec 17 :=
  let update := fun k old => bankWord k old wr next_wr take sealNow hit0 hit1
  (update 0 a, update 1 b, update 2 c)

/-- Mathematical sum is exact before clipping even when both sample lanes contribute. -/
theorem binTotal_exact (old : BitVec 17) (h0 h1 : BitVec 1) :
    (binTotal old h0 h1).toNat = (old.extractLsb' 0 16).toNat + h0.toNat + h1.toNat := by
  have low := (old.extractLsb' 0 16).isLt
  have x := h0.isLt
  have y := h1.isLt
  simp only [binTotal, BitVec.toNat_add, BitVec.toNat_setWidth]
  change (old.extractLsb' 0 16).toNat < 65536 at low
  change h0.toNat < 2 at x
  change h1.toNat < 2 at y
  simp only [Nat.reducePow]
  omega

/-- All added weight appears in the count, capped at 65,535. Beyond the cap the flag is sticky. -/
theorem binAdd_exact (old : BitVec 17) (h0 h1 : BitVec 1) :
    let n := (old.extractLsb' 0 16).toNat + h0.toNat + h1.toNat
    (binAdd old h0 h1).extractLsb' 0 16 = BitVec.ofNat 16 (min 65535 n) ∧
    (binAdd old h0 h1).extractLsb' 16 1 =
      (if 65535 < n then (1 : BitVec 1) else old.extractLsb' 16 1) := by
  dsimp only
  have total := binTotal_exact old h0 h1
  by_cases overflow : binTotal old h0 h1 > 65535
  · have over : 65535 < (old.extractLsb' 0 16).toNat + h0.toNat + h1.toNat := by
      change 65535 < (binTotal old h0 h1).toNat at overflow
      omega
    rw [binAdd, ite_eq_left overflow, ite_eq_left over, Nat.min_eq_left (by omega)]
    decide
  · have under : (old.extractLsb' 0 16).toNat + h0.toNat + h1.toNat ≤ 65535 := by
      change ¬65535 < (binTotal old h0 h1).toNat at overflow
      omega
    rw [binAdd, ite_eq_right overflow, ite_eq_right (by omega), Nat.min_eq_right under, ← total,
      BitVec.ofNat_toNat, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
    exact ⟨rfl, rfl⟩

theorem bank_isolation (k wr next_wr : BitVec 2) (old : BitVec 17)
    (take sealNow h0 h1 : BitVec 1) (neverClear : ¬(sealNow = 1 ∧ next_wr = k))
    (neverWrite : ¬(take = 1 ∧ wr = k)) :
    bankWord k old wr next_wr take sealNow h0 h1 = old := by
  simp only [bankWord, ite_eq_right neverClear, ite_eq_right neverWrite]

/-- One MSB-first polynomial-division step using x^16 + x^12 + x^5 + 1. -/
def crcBit (crc : BitVec 16) (input : BitVec 1) : BitVec 16 :=
  let shifted := crc.extractLsb' 0 15 ++ 0#1
  let feedback := crc.extractLsb' 15 1 ^^^ input
  shifted ^^^ (if feedback = 1 then 0x1021 else 0)

def crcPrefix (crc : BitVec 16) (data : BitVec 32) : Nat → BitVec 16
  | 0 => crc
  | n + 1 => crcBit (crcPrefix crc data n) (data.extractLsb' (31 - n) 1)

def crcStep (crc : BitVec 16) (data : BitVec 32) : BitVec 16 := crcPrefix crc data 32

/-- Standard MSB-first check values for ASCII 1234 and ASCII 12345678 from seed FFFF. -/
theorem crc_check_values :
    crcStep 0xffff 0x31323334 = 0x5349 ∧
      crcStep (crcStep 0xffff 0x31323334) 0x35363738 = 0xa12b := by cbv

end Photon
