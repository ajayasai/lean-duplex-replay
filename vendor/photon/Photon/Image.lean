import Photon.Spec

namespace Photon

theorem image_pack_read (p : Image) : packImage (imageAt p) = p := by
  simp only [packImage, imageAt]
  bv_checked

theorem image_read_pack (f : Nat → LagTile) (k : Nat) (hk : k < 8) :
    imageAt (packImage f) k = f k := by
  have cases8 : ∀ x : Fin 8, x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 := by decide
  rcases cases8 ⟨k,hk⟩ with h | h | h | h | h | h | h | h <;>
    change k = _ at h <;> subst k <;> simp [imageAt, packImage] <;> bv_checked

theorem tile_at_image (p : Image) (k j : Nat) (hj : j < 16) :
    tileAt (imageAt p k) j = readBin p (16*k+j) := by
  ext b hb
  have bound : 17*j+b < 272 := by omega
  have assoc : 272*k+(17*j+b) = 17*(16*k+j)+b := by omega
  simp [tileAt, imageAt, readBin, bound, assoc]

/-- Each phase compares the destination sample with the source at its own causal time. -/
def firstHit (s : State) (i : Inputs) (k j : Nat) :=
  tileHit j i.v0 (s.lags_q.extractLsb' k 1) s.pairs_q (s.hist_q.extractLsb' (4*k) 4) i.m0

def secondHit (s : State) (i : Inputs) (k j : Nat) :=
  tileHit j i.v1 (s.lags_q.extractLsb' k 1) s.pairs_q
    ((historyStep s.hist_q i.v0 i.v1 i.m0 i.m1).1.extractLsb' (4*k) 4) i.m1

theorem all_banks_word (s : State) (i : Inputs) (k j : Nat) (hk : k < 8) (hj : j < 16)
    (running : ¬flushing s i) :
    let n := 16*k+j
    let post := (step s i).1
    let r := ringCtl s i
    (readBin post.a_q n, readBin post.b_q n, readBin post.c_q n) =
      binStep (readBin s.a_q n) (readBin s.b_q n) (readBin s.c_q n) s.wr_q (Ring.next r).wr
        r.2.2.1 (Ring.didSeal r) (firstHit s i k j) (secondHit s i k j) := by
  dsimp only
  simp only [← tile_at_image _ k j hj, step, running, ite_false, image_read_pack _ _ hk,
    updateTile, tile_bin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj, tileCell, firstHit, secondHit]

theorem bank_word_edge (s : State) (i : Inputs) (id : BitVec 2) (k j : Nat)
    (hi : id ≠ 3) (hk : k < 8) (hj : j < 16) (running : ¬flushing s i) :
    readBin (bank (step s i).1 id) (16*k+j) =
      bankWord id (readBin (bank s id) (16*k+j)) s.wr_q (Ring.next (ringCtl s i)).wr
        (ringCtl s i).2.2.1 (Ring.didSeal (ringCtl s i)) (firstHit s i k j) (secondHit s i k j) := by
  have eq := all_banks_word s i k j hk hj running
  have ids : ∀ x : BitVec 2, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases ids id with h | h | h | h
  · subst id; simpa [bank, binStep] using congrArg Prod.fst eq
  · subst id; simpa [bank, binStep] using congrArg (fun p => p.2.1) eq
  · subst id; simpa [bank, binStep] using congrArg (fun p => p.2.2) eq
  · contradiction

end Photon
