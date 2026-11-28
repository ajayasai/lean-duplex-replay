import Photon.Data
import Photon.Extracted

namespace Photon.CRCMatrix

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

private def Additive {n : Nat} (f : BitVec 16 → BitVec 32 → BitVec n) : Prop :=
  ∀ c d x y, f (c ^^^ d) (x ^^^ y) = f c x ^^^ f d y

private theorem xorAdd {f g : BitVec 16 → BitVec 32 → BitVec n} (hf : Additive f) (hg : Additive g) :
    Additive (fun c x => f c x ^^^ g c x) := by
  intro a b x y
  dsimp only
  rw [hf, hg]
  ac_rfl

private theorem appendAdd {f : BitVec 16 → BitVec 32 → BitVec n} {g : BitVec 16 → BitVec 32 → BitVec m}
    (hf : Additive f) (hg : Additive g) : Additive (fun c x => f c x ++ g c x) := by
  intro a b x y
  dsimp only
  rw [hf, hg, BitVec.xor_append]

private theorem sliceAdd {f : BitVec 16 → BitVec 32 → BitVec n} (k w : Nat)
    (hf : Additive f) : Additive (fun c x => (f c x).extractLsb' k w) := by
  intro a b x y
  dsimp only
  rw [hf, BitVec.extractLsb'_xor]

/-- Composition of XOR, bit selection and concatenation preserves additivity. -/
private theorem network_linear : Additive Net.ph_crc := by
  unfold Net.ph_crc
  repeat' first | apply appendAdd | apply xorAdd | apply sliceAdd | exact fun _ _ _ _ => rfl

private theorem feedback_linear (p q : BitVec 1) :
    (if p ^^^ q = 1 then (0x1021 : BitVec 16) else 0) =
      ((if p = 1 then (0x1021 : BitVec 16) else 0) ^^^ (if q = 1 then (0x1021 : BitVec 16) else 0)) := by decide +revert

private theorem bit_linear (a b : BitVec 16) (x y : BitVec 1) :
    crcBit (a ^^^ b) (x ^^^ y) = crcBit a x ^^^ crcBit b y := by
  have feedback : (a ^^^ b).extractLsb' 15 1 ^^^ (x ^^^ y) =
      (a.extractLsb' 15 1 ^^^ x) ^^^ (b.extractLsb' 15 1 ^^^ y) := by
    rw [BitVec.extractLsb'_xor]; ac_rfl
  have shift : (a ^^^ b).extractLsb' 0 15 ++ 0#1 =
      (a.extractLsb' 0 15 ++ 0#1) ^^^ (b.extractLsb' 0 15 ++ 0#1) := by
    rw [BitVec.xor_append, BitVec.extractLsb'_xor]; rfl
  unfold crcBit
  dsimp only
  rw [feedback, feedback_linear, shift]
  ac_rfl


/-- Every finite prefix of the serial reference is additive in both inputs jointly. -/
private theorem serial_linear (a b : BitVec 16) (x y : BitVec 32) (n : Nat) :
    crcPrefix (a ^^^ b) (x ^^^ y) n = crcPrefix a x n ^^^ crcPrefix b y n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [crcPrefix, ih, BitVec.extractLsb'_xor, bit_linear]

/-- Reconstruct the low n bits of a 48-bit input as a sum of selected basis vectors. -/
private def partialWord (x : BitVec 48) : Nat → BitVec 48
  | 0 => 0
  | n + 1 => partialWord x n ^^^ (if x.getLsbD n then 1#48 <<< n else 0)

private theorem onehot (n i : Nat) (hi : i < 48) :
    (1#48 <<< n).getLsbD i = decide (i = n) := by
  by_cases e : i = n
  · subst i; simp [hi]
  · by_cases lt : i < n
    · simp [hi, lt, e]
    · have nz : i - n ≠ 0 := by omega
      simp [hi, lt, nz, e]

private theorem partial_bit (x : BitVec 48) (n i : Nat) (hi : i < 48) :
    (partialWord x n).getLsbD i = (if i < n then x.getLsbD i else false) := by
  induction n with
  | zero => simp [partialWord]
  | succ n ih =>
    rw [partialWord, BitVec.getLsbD_xor, ih]
    by_cases eq : i = n
    · subst i; cases x.getLsbD n <;> simp [onehot _ _ hi]
    · have same : (i < n + 1) ↔ i < n := by omega
      cases x.getLsbD n <;> simp [onehot _ _ hi, eq, same]

private theorem partial_full (x : BitVec 48) : partialWord x 48 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [partial_bit x 48 i hi, ite_eq_left hi]

private def circuit (x : BitVec 48) := Net.ph_crc (x.extractLsb' 32 16) (x.extractLsb' 0 32)
private def serial (x : BitVec 48) := crcStep (x.extractLsb' 32 16) (x.extractLsb' 0 32)

/-- Check the image of every one-hot input against the reference by kernel evaluation. -/
theorem basis_refines (n : Fin 48) : circuit (1#48 <<< n.val) = serial (1#48 <<< n.val) := by
  have h : decide (∀ j : Fin 48, circuit (1#48 <<< j.val) = serial (1#48 <<< j.val)) = true := by cbv
  exact of_decide_eq_true h n

private theorem partial_eq (x : BitVec 48) (n : Nat) (h : n ≤ 48) :
    circuit (partialWord x n) = serial (partialWord x n) := by
  induction n with
  | zero => cbv
  | succ n ih =>
    have combineL (u v : BitVec 48) : circuit (u ^^^ v) = circuit u ^^^ circuit v := by
      simp only [circuit, BitVec.extractLsb'_xor]; exact network_linear _ _ _ _
    have combineR (u v : BitVec 48) : serial (u ^^^ v) = serial u ^^^ serial v := by
      simp only [serial, crcStep, BitVec.extractLsb'_xor, serial_linear]
    rw [partialWord, combineL, combineR, ih (by omega)]
    split
    · rw [basis_refines ⟨n, by omega⟩]
    · have zero : circuit 0 = serial 0 := by cbv
      rw [zero]

/-- Equal images on a basis and additivity imply equivalence on every 16+32-bit input. -/
theorem refines (c : BitVec 16) (d : BitVec 32) : Net.ph_crc c d = crcStep c d := by
  have h := partial_eq (c ++ d) 48 (by decide)
  simpa only [partial_full, circuit, serial, BitVec.extractLsb'_append_eq_left,
    BitVec.extractLsb'_append_eq_right] using h

end Photon.CRCMatrix
