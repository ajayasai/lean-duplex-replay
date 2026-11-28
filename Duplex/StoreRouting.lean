import Duplex.Store

namespace Duplex.Store

def region (n k : Nat) (old : BitVec (64*n)) (data : Word) (rst we : BitVec 1)
    (idx i0 i1 : BitVec k) :=
  (write old data rst we idx.toNat, word old i0.toNat, word old i1.toNat)

def sectionAt (p : BitVec w) (start len : Nat) : BitVec (64*len) :=
  p.extractLsb' (64*start) (64*len)

theorem word_section (p : BitVec w) (start len j : Nat) (hj : j < len) :
    word (sectionAt p start len) j = word p (start+j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : 64*j+i < 64*len := by omega
  have off : 64*start+(64*j+i) = 64*(start+j)+i := by omega
  simp only [word, sectionAt, BitVec.getLsbD_extractLsb', hi, bound, decide_true, Bool.true_and, off]

private theorem word_join {a b n : Nat} (lo : BitVec (64*a)) (high : BitVec (64*b))
    (sz : 64*b + 64*a = 64*n) (j : Nat) :
    word ((high ++ lo).cast sz) j =
      if j < a then word lo j else word high (j-a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hi,
    decide_true, Bool.true_and]
  by_cases below : j < a
  · rw [ite_eq_left below, ite_eq_left (by omega)]
    simp [hi]
  · rw [ite_eq_right below, ite_eq_right (by omega)]
    have off : 64*j+i-64*a = 64*(j-a)+i := by omega
    simp [off, hi]

/-- Splitting storage across two adjacent ranges preserves each mathematical word. -/
theorem join_write {a b n : Nat} (p : BitVec (64*n)) (data : Word) (rst we eL eH : BitVec 1)
    (idx wL wH : Nat) (sz : 64*b + 64*a = 64*n)
    (routeL : ∀ j, j < a → (eL = 1 ∧ wL = j ↔ we = 1 ∧ idx = j))
    (routeH : ∀ j, j < b → (eH = 1 ∧ wH = j ↔ we = 1 ∧ idx = a+j)) :
    ((write (sectionAt p a b) data rst eH wH ++ write (sectionAt p 0 a) data rst eL wL).cast sz) =
      write p data rst we idx := by
  apply words_ext
  intro j hj
  rw [word_join, word_write _ _ _ _ _ _ hj]
  by_cases lo : j < a
  · rw [ite_eq_left lo, word_write _ _ _ _ _ _ lo, word_section _ _ _ _ lo, Nat.zero_add]
    simp only [cell, routeL _ lo]
  · have hi : j - a < b := by omega
    rw [ite_eq_right lo, word_write _ _ _ _ _ _ hi, word_section _ _ _ _ hi]
    have eq : a + (j-a) = j := by omega
    simp only [cell, routeH _ hi, eq]

/-- Routing either read port may also select the zero outside a partial final range. -/
theorem join_read {a b n : Nat} (p : BitVec (64*n)) (idx lo hi : Nat) (sz : a+b=n)
    (useLow useHigh : Prop) [Decidable useLow] [Decidable useHigh]
    (lower : useLow → lo < a ∧ idx = lo)
    (upper : ¬useLow → useHigh → hi < b ∧ idx = a+hi)
    (outside : ¬useLow → ¬useHigh → n ≤ idx) :
    (if useLow then word (sectionAt p 0 a) lo else
     if useHigh then word (sectionAt p a b) hi else 0) = word p idx := by
  by_cases l : useLow
  · obtain ⟨fit, addr⟩ := lower l
    rw [ite_eq_left l, word_section _ _ _ _ fit, Nat.zero_add, addr]
  · rw [ite_eq_right l]
    by_cases h : useHigh
    · obtain ⟨fit, addr⟩ := upper l h
      rw [ite_eq_left h, word_section _ _ _ _ fit, addr]
    · rw [ite_eq_right h, word_outside p idx (outside l h)]

private theorem gate_low (e h : BitVec 1) : e &&& ~~~h = 1 ↔ e = 1 ∧ h ≠ 1 := by decide +revert
private theorem gate_high (e h : BitVec 1) : e &&& h = 1 ↔ e = 1 ∧ h = 1 := by decide +revert

def fieldsOk (n k : Nat) (a : BitVec (k+1)) : Prop :=
  let low := (a.extractLsb' 0 k).toNat
  low < n ∧ a.toNat = (if a.extractLsb' k 1 = 1 then n+low else low)

def regular (n k : Nat) (old : BitVec (64*(n+n))) (data : Word) (rst we : BitVec 1)
    (idx i0 i1 : BitVec (k+1)) :=
  let low := region n k (sectionAt old 0 n) data rst (we &&& ~~~(idx.extractLsb' k 1))
    (idx.extractLsb' 0 k) (i0.extractLsb' 0 k) (i1.extractLsb' 0 k)
  let hi := region n k (sectionAt old n n) data rst (we &&& idx.extractLsb' k 1)
    (idx.extractLsb' 0 k) (i0.extractLsb' 0 k) (i1.extractLsb' 0 k)
  ((hi.1 ++ low.1).cast (by omega : 64*n + 64*n = 64*(n+n)),
   if i0.extractLsb' k 1 = 1 then hi.2.1 else low.2.1,
   if i1.extractLsb' k 1 = 1 then hi.2.2 else low.2.2)

theorem regular_region (n k : Nat) (valid : ∀ a, fieldsOk n k a) :
    regular n k = region (n+n) (k+1) := by
  funext old data rst we idx i0 i1
  have readback (i : BitVec (k+1)) :
      (if i.extractLsb' k 1 = 1 then word (sectionAt old n n) (i.extractLsb' 0 k).toNat
       else word (sectionAt old 0 n) (i.extractLsb' 0 k).toNat) = word old i.toNat := by
    obtain ⟨fit, address⟩ := valid i
    by_cases top : i.extractLsb' k 1 = 1
    · rw [ite_eq_left top, word_section _ _ _ _ fit, address, ite_eq_left top]
    · rw [ite_eq_right top, word_section _ _ _ _ fit, Nat.zero_add, address, ite_eq_right top]
  refine Prod.ext ?_ (Prod.ext (readback i0) (readback i1))
  apply join_write (a := n) (b := n) old data rst we _ _ _ _ _ (by omega)
  · intro j hj
    rw [gate_low]
    obtain ⟨fit, address⟩ := valid idx
    by_cases top : idx.extractLsb' k 1 = 1
    · rw [ite_eq_left top] at address
      have far : idx.toNat ≠ j := by omega
      simp only [ne_eq, top, far, eq_self, not_true_eq_false, and_false, false_and]
    · rw [ite_eq_right top] at address
      simp only [ne_eq, top, not_false_eq_true, and_true, address]
  · intro j hj
    rw [gate_high]
    obtain ⟨fit, address⟩ := valid idx
    by_cases top : idx.extractLsb' k 1 = 1
    · rw [ite_eq_left top] at address
      simp only [top, and_true, address, Nat.add_left_cancel_iff]
    · rw [ite_eq_right top] at address
      have far : idx.toNat ≠ n+j := by omega
      simp only [top, and_false, false_and, far]

end Duplex.Store
