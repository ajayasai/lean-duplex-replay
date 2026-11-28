import Std

namespace Duplex.Store

abbrev Word := BitVec 64
abbrev Image := BitVec (64*130)

/-- Word zero occupies the least significant 64 bits. Slices above the image return zero. -/
def word (p : BitVec w) (j : Nat) : Word := p.extractLsb' (64*j) 64

def read (p : Image) (idx : BitVec 8) : Word := word p idx.toNat

/-- Construct a word-addressed register image directly from its mathematical contents. -/
def pack (n : Nat) (f : Nat → Word) : BitVec (64*n) :=
  (BitVec.ofBoolListLE (List.ofFn (n := 64*n) (fun b => (f (b.val / 64)).getLsbD (b.val % 64)))).cast (by simp)

theorem word_pack (n : Nat) (f : Nat → Word) (j : Nat) (hj : j < n) :
    word (pack n f) j = f j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have fit : 64*j + i < 64*n := by omega
  have div : (64*j + i)/64 = j := by omega
  have mod : (64*j + i)%64 = i := by omega
  simp only [word, pack, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp [fit, div, mod]

theorem word_outside (p : BitVec (64*n)) (j : Nat) (h : n ≤ j) : word p j = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [word, hi, BitVec.getLsbD_of_ge p (64*j+i) (by omega)]

theorem words_ext {n : Nat} (a b : BitVec (64*n))
    (h : ∀ j, j < n → word a j = word b j) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro x hx
  have eq := congrArg (fun w : Word => w.getLsbD (x%64)) (h (x/64) (by omega))
  have off : 64*(x/64) + x%64 = x := by omega
  simpa [word, off, Nat.mod_lt _ (by decide : 0 < 64)] using eq

def cell (old data : Word) (rst we : BitVec 1) (idx j : Nat) : Word :=
  if rst = 1 then 0 else if we = 1 ∧ idx = j then data else old

def write {n : Nat} (p : BitVec (64*n)) (data : Word) (rst we : BitVec 1) (idx : Nat) :
    BitVec (64*n) := pack n fun j => cell (word p j) data rst we idx j

theorem word_write (p : BitVec (64*n)) (data : Word) (rst we : BitVec 1) (idx j : Nat) (hj : j < n) :
    word (write p data rst we idx) j = cell (word p j) data rst we idx j :=
  word_pack _ _ _ hj

def select (a b : Image) (which : BitVec 1) : Image := if which = 1 then b else a

def step (a b : Image) (data : Word) (rst we wr : BitVec 1) (idx : BitVec 8)
    (r0 : BitVec 1) (i0 : BitVec 8) (r1 : BitVec 1) (i1 : BitVec 8) :=
  (write a data rst (if wr = 0 then we else 0) idx.toNat,
   write b data rst (if wr = 1 then we else 0) idx.toNat,
   read (select a b r0) i0, read (select a b r1) i1)

theorem no_write (p : BitVec (64*n)) (data : Word) (idx : Nat) :
    write p data 0 0 idx = p := by
  apply words_ext
  intro j hj
  simp only [word_write _ _ _ _ _ _ hj, cell]
  simp

theorem reset_write (p : BitVec (64*n)) (data : Word) (we : BitVec 1) (idx : Nat) :
    write p data 1 we idx = 0 := by
  apply words_ext
  intro j hj
  rw [word_write _ _ _ _ _ _ hj]
  simp [cell, word]

theorem invalid_write (p : Image) (data : Word) (we : BitVec 1) (idx : Nat) (bad : 130 ≤ idx) :
    write p data 0 we idx = p := by
  apply words_ext
  intro j hj
  simp [word_write _ _ _ _ _ _ hj, cell, show idx ≠ j by omega]

theorem other_slot_holds (a b : Image) (data : Word) (we wr id : BitVec 1) (idx : BitVec 8)
    (r0 : BitVec 1) (i0 : BitVec 8) (r1 : BitVec 1) (i1 : BitVec 8) (other : id ≠ wr) :
    let n := step a b data 0 we wr idx r0 i0 r1 i1
    select n.1 n.2.1 id = select a b id := by
  have bits : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bits wr with hw|hw <;> rcases bits id with hi|hi <;> subst wr <;> subst id <;>
    first | contradiction | simp [step, select] <;> apply no_write

end Duplex.Store
