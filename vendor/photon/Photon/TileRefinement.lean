import Photon.Tile
import Photon.DataRefinement

namespace Photon

private theorem coincidence_gate (u v w x y : BitVec 1) :
    u &&& v &&& w &&& x &&& y =
      (if u = 1 ∧ v = 1 ∧ w = 1 ∧ x = 1 ∧ y = 1 then 1 else 0) := by decide +revert

/-- The actual sixteen elaborated bin instances, including source/destination order
    and bank packing, agree with the independently indexed tile model. -/
theorem tile_refines (a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag) :
    Net.ph_tile a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag =
      tileStep a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag := by
  have bin_eq : Net.ph_bin = binStep := by funext; apply bin_refines
  simp only [Net.ph_tile, Net.link_ph_tile, bin_eq, tileStep, tilePack, tileCell, tileAt,
    tileHit, coincidence_gate, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod]

end Photon
