import Photon.Data
import Photon.Checked

namespace Photon

/-- Sixteen independent 17-bit counters per lag and per physical bank. -/
abbrev LagTile := BitVec 272
abbrev TileResult := LagTile × LagTile × LagTile

def tileAt (tile : LagTile) (j : Nat) : BitVec 17 := tile.extractLsb' (17 * j) 17

def tilePack (f : Nat → BitVec 17) : LagTile :=
  f 15 ++ f 14 ++ f 13 ++ f 12 ++ f 11 ++ f 10 ++ f 9 ++ f 8 ++
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

/-- Coincidence uses the earlier *source* channel and the present *destination* channel. -/
def tileHit (j : Nat) (valid lag : BitVec 1) (pairs : BitVec 16) (past present : BitVec 4) : BitVec 1 :=
  if valid = 1 ∧ lag = 1 ∧ pairs.extractLsb' j 1 = 1 ∧
      past.extractLsb' (j / 4) 1 = 1 ∧ present.extractLsb' (j % 4) 1 = 1 then 1 else 0

def tileCell (a b c : LagTile) (wr nextWr : BitVec 2) (take closing v0 v1 : BitVec 1)
    (m0 m1 p0 p1 : BitVec 4) (pairs : BitVec 16) (lag : BitVec 1) (j : Nat) :=
  binStep (tileAt a j) (tileAt b j) (tileAt c j) wr nextWr take closing
    (tileHit j v0 lag pairs p0 m0) (tileHit j v1 lag pairs p1 m1)

def tileStep (a b c : LagTile) (wr nextWr : BitVec 2) (take closing v0 v1 : BitVec 1)
    (m0 m1 p0 p1 : BitVec 4) (pairs : BitVec 16) (lag : BitVec 1) : TileResult :=
  let cell := tileCell a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag
  (tilePack (fun j => (cell j).1), tilePack (fun j => (cell j).2.1), tilePack (fun j => (cell j).2.2))

private theorem split16 (j : Fin 16) :
    j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 := by decide +revert

theorem tile_read_pack (f : Nat → BitVec 17) (j : Nat) (hj : j < 16) :
    tileAt (tilePack f) j = f j := by
  rcases split16 ⟨j, hj⟩ with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    change j = _ at h <;> subst j <;> simp [tileAt, tilePack] <;> bv_checked

theorem tile_pack_read (t : LagTile) : tilePack (tileAt t) = t := by
  simp only [tilePack, tileAt]
  bv_checked

/-- Every lane of the updated bank images implements its own independently addressed bin. -/
theorem tile_bin (a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag)
    (j : Nat) (hj : j < 16) :
    let t := tileStep a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag
    (tileAt t.1 j, tileAt t.2.1 j, tileAt t.2.2 j) =
      tileCell a b c wr nextWr take closing v0 v1 m0 m1 p0 p1 pairs lag j := by
  simp [tileStep, tile_read_pack _ _ hj]

end Photon
