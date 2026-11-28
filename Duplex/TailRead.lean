import Duplex.Extracted
import Duplex.Store
import Photon.Checked

namespace Duplex.Store

/-- Both physical read ports of the two-word tail select their own mathematical word. -/
theorem tail_reads (image : BitVec 128) (d : Word) (rst we idx a b : BitVec 1) :
    (Net.dr_span2 image d rst we idx a b).2 =
      (word image a.toNat, word image b.toNat) := by
  have addr : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases addr a with h|h <;> subst a <;> rcases addr b with h|h <;> subst b <;>
    simp only [Net.dr_span2, word, Prod.mk.injEq] <;> bv_checked

end Duplex.Store
