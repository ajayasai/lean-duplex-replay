import Photon.Tile
import Photon.Types

namespace Photon
namespace Science

/-- Sample histories are mathematical lists, newest detector tick first. -/
def earlier (samples : List (BitVec 4)) (k : Nat) : BitVec 4 := samples[k]?.getD 0

/-- k is lag minus one. Missing predecessors contribute no photon. -/
def coincidence (k j : Nat) (pairs : BitVec 16) (lags : BitVec 8)
    (past : List (BitVec 4)) (current : BitVec 4) : Nat :=
  if lags.extractLsb' k 1 = 1 ∧ pairs.extractLsb' j 1 = 1 ∧
      (earlier past k).extractLsb' (j / 4) 1 = 1 ∧ current.extractLsb' (j % 4) 1 = 1 then 1 else 0

/-- Sum over every tick and its predecessor at the requested positive lag. -/
def pairCount (k j : Nat) (pairs : BitVec 16) (lags : BitVec 8) : List (BitVec 4) → Nat
  | [] => 0
  | m :: past => pairCount k j pairs lags past + coincidence k j pairs lags past m

def prependLane (valid : BitVec 1) (mask : BitVec 4) (past : List (BitVec 4)) :=
  if valid = 1 then mask :: past else past

def beatSamples (i : Inputs) (past : List (BitVec 4)) :=
  prependLane i.v1 i.m1 (prependLane i.v0 i.m0 past)

def historyAgrees (h : BitVec 32) (past : List (BitVec 4)) : Prop :=
  ∀ k, k < 8 → h.extractLsb' (4*k) 4 = earlier past k

theorem empty_history : historyAgrees 0 [] := by
  intro k _
  simp [earlier, BitVec.extractLsb'_zero]

theorem push_history {h : BitVec 32} {past : List (BitVec 4)} (ok : historyAgrees h past)
    (m : BitVec 4) : historyAgrees (pushHistory h m) (m :: past) := by
  intro k hk
  cases k with
  | zero => simpa [earlier] using latest_mask h m
  | succ n =>
    change (pushHistory h m).extractLsb' (4*(n+1)) 4 = earlier past n
    rw [← ok n (by omega)]
    unfold pushHistory
    rw [BitVec.extractLsb'_append_eq_of_le (by omega : 4 ≤ 4*(n+1))]
    rw [show 4 * (n + 1) - 4 = 4 * n by omega]
    exact BitVec.extractLsb'_extractLsb'_of_le (by omega)

theorem history_beat {h : BitVec 32} {past : List (BitVec 4)} (ok : historyAgrees h past)
    (i : Inputs) :
    historyAgrees (historyStep h i.v0 i.v1 i.m0 i.m1).1 (prependLane i.v0 i.m0 past) ∧
    historyAgrees (historyStep h i.v0 i.v1 i.m0 i.m1).2 (beatSamples i past) := by
  have bits : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases bits i.v0 with f | f <;> rcases bits i.v1 with g | g <;>
    simp [historyStep, prependLane, beatSamples, f, g, ok, push_history ok, push_history (push_history ok i.m0)]

def represents (w : BitVec 17) (n : Nat) : Prop :=
  (w.extractLsb' 0 16).toNat = min 65535 n ∧
  w.extractLsb' 16 1 = if n > 65535 then 1 else 0

theorem zero_count : represents 0 0 := by unfold represents; decide

theorem add_count {w : BitVec 17} {n : Nat} (ok : represents w n) (h0 h1 : BitVec 1) :
    represents (binAdd w h0 h1) (n + h0.toNat + h1.toNat) := by
  obtain ⟨lo, flag⟩ := ok
  obtain ⟨value, sticky⟩ := binAdd_exact w h0 h1
  constructor
  · rw [value, BitVec.toNat_ofNat, lo]
    change min 65535 (min 65535 n + h0.toNat + h1.toNat) % 65536 = _
    omega
  · rw [sticky, lo, flag]
    repeat' split
    all_goals first | rfl | exfalso; omega

private theorem count_lane (k j : Nat) (pairs : BitVec 16) (lags : BitVec 8)
    (past : List (BitVec 4)) (valid : BitVec 1) (m : BitVec 4) :
    pairCount k j pairs lags (prependLane valid m past) =
      pairCount k j pairs lags past +
        (tileHit j valid (lags.extractLsb' k 1) pairs (earlier past k) m).toNat := by
  by_cases v : valid = 1
  · simp only [prependLane, v, ite_true, pairCount, coincidence, tileHit, true_and]
    split <;> simp
  · simp only [prependLane, tileHit, v, false_and, ite_false]
    exact (Nat.add_zero _).symm

theorem count_beat {h : BitVec 32} {past : List (BitVec 4)} (ok : historyAgrees h past)
    (i : Inputs) (k j : Nat) (hk : k < 8) (pairs : BitVec 16) (lags : BitVec 8) :
    pairCount k j pairs lags (beatSamples i past) =
      pairCount k j pairs lags past +
        (tileHit j i.v0 (lags.extractLsb' k 1) pairs (h.extractLsb' (4*k) 4) i.m0).toNat +
        (tileHit j i.v1 (lags.extractLsb' k 1) pairs
          ((historyStep h i.v0 i.v1 i.m0 i.m1).1.extractLsb' (4*k) 4) i.m1).toNat := by
  have mid := (history_beat ok i).1
  rw [beatSamples, count_lane, count_lane, ok k hk, mid k hk]

end Science
end Photon
