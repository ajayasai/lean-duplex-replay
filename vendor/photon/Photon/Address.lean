import Photon.Types

namespace Photon

/-- Recover one 17-bit record using the address-bit mux tree from the netlist. -/
def muxRead (n : Nat) (a : BitVec 7) (p : BitVec (17 * 2^n)) : BitVec 17 :=
  match n with
  | 0 => p
  | n+1 =>
    let w := 17 * 2^n
    let half := if a.extractLsb' n 1 = 1 then p.extractLsb' w w else p.extractLsb' 0 w
    muxRead n a half

private def offset (a : BitVec 7) : Nat → Nat
  | 0 => 0
  | n+1 => (if a.extractLsb' n 1 = 1 then 17*2^n else 0) + offset a n

private theorem offset_bound (a : BitVec 7) (n : Nat) : offset a n + 17 ≤ 17 * 2^n := by
  induction n with
  | zero => decide +revert
  | succ n ih =>
    simp only [offset, Nat.pow_succ]
    split <;> omega

private theorem slice_slice (p : BitVec w) (a b k len : Nat) (fits : b + len ≤ k) :
    (p.extractLsb' a k).extractLsb' b len = p.extractLsb' (a+b) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : b+j < k := by omega
  simp [BitVec.getLsbD_extractLsb', hj, h, Nat.add_assoc]

private theorem mux_offset (n : Nat) (a : BitVec 7) (p : BitVec (17 * 2^n)) :
    muxRead n a p = p.extractLsb' (offset a n) 17 := by
  induction n with
  | zero => simp [muxRead, offset]
  | succ n ih =>
    simp only [muxRead, offset, ih]
    split <;> rw [slice_slice _ _ _ _ _ (offset_bound a n)]

theorem mux_reads_index (a : BitVec 7) (p : Image) :
    muxRead 7 a p = p.extractLsb' (17*a.toNat) 17 := by
  have offsets : ∀ addr : BitVec 7, offset addr 7 = 17 * addr.toNat := by decide
  rw [mux_offset, offsets]

end Photon
