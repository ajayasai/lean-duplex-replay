import Duplex.Phase
import Duplex.Values

namespace Duplex.Packet

/-- The independently checksummed serial words of the two source images at the front. -/
def reference (s : State) (k : Nat) : Store.Word :=
  Photon.Readout.expected (Photon.bank s.a s.a.rd_q) (Photon.frameMeta s.a s.a.rd_q) k ++
  Photon.Readout.expected (Photon.bank s.b s.b.rd_q) (Photon.frameMeta s.b s.b.rd_q) k

/-- The already written prefix belongs to the two current reader snapshots. -/
def Partial (s : State) : Prop :=
  ∀ k, k < s.fill.toNat → Store.word (slot s s.wr) k = reference s k

private theorem receiver_snapshots {s : State} {pa pb : List (BitVec 4)} (ok : Phase.Invariant s pa pb)
    (i : Inputs) (run : i.rst = 0) (busy : s.a.count_q ≠ 0) (ongoing : (outcome s i).publish ≠ 1) :
    ∀ k, reference (step s i).1 k = reference s k := by
  have same := Acq.joint_controls ok.locked (Phase.shared s i)
  have pop := (Phase.motion i ok).2.1
  have left : Photon.Ring.didPop (Photon.ringCtl s.a (inputA s i)) = 0 :=
    (by decide : ∀ z : BitVec 1, z ≠ 1 → z = 0) _ (pop ▸ ongoing)
  have right := same ▸ left
  have count : s.a.count_q = s.b.count_q := congrArg Photon.Ring.State.count ok.locked.ring
  obtain ⟨a, am⟩ := Photon.reader_holds s.a (inputA s i) ok.countsA.ring run busy left
  obtain ⟨b, bm⟩ := Photon.reader_holds s.b (inputB s i) ok.countsB.ring run (count ▸ busy) right
  intro k
  simp only [reference, step, captureA, captureB, a, am, b, bm]

private theorem plus_one (x : BitVec 8) (bound : x ≤ 129) : (x+1).toNat = x.toNat+1 := by
  decide +revert

private theorem bounded (x : BitVec 8) (bound : x ≤ 129) : x.toNat ≤ 129 := by
  decide +revert

theorem partial_next {s : State} {pa pb : List (BitVec 4)} (i : Inputs)
    (ok : Phase.Invariant s pa pb) (partial_ : Partial s) : Partial (step s i).1 := by
  intro k before
  by_cases run : i.rst = 0
  · have cmd : (command s i).rst = 0 := run
    obtain ⟨_, _, wr, fill⟩ := Ctrl.publication_motion (controlOf s) (command s i) ok.ctrl cmd
    change (step s i).1.fill = (if (outcome s i).publish = 1 then 0 else
      if (outcome s i).take = 1 then s.fill + 1 else s.fill) at fill
    change (step s i).1.wr = (if (outcome s i).publish = 1 then ~~~s.wr else s.wr) at wr
    rw [fill] at before
    by_cases pub : (outcome s i).publish = 1
    · rw [ite_eq_left pub] at before; exact False.elim (Nat.not_lt_zero k before)
    rw [ite_eq_right pub] at before wr
    have capacity : s.fill.toNat ≤ 129 := bounded _ ok.ctrl.1
    by_cases take : (outcome s i).take = 1
    · rw [ite_eq_left take, plus_one s.fill ok.ctrl.1] at before
      have bk : k < 130 := by omega
      have busy := ((Phase.motion i ok).2.2.1 take).2
      rw [receiver_snapshots ok i run busy pub, wr, slot_edge, ite_eq_left rfl,
        Store.word_write _ _ _ _ _ _ bk]
      by_cases last : s.fill.toNat = k
      · rw [Store.cell, ite_eq_right (by rw [run]; decide), ite_eq_left ⟨take,last⟩, ← last]
        exact Phase.admitted_pair ok i take
      · rw [Store.cell, ite_eq_right (by rw [run]; decide), ite_eq_right (fun h => last h.2)]
        exact partial_ k (by omega)
    · rw [ite_eq_right take] at before
      have busy : s.a.count_q ≠ 0 := by
        intro empty
        have atZero : s.a.pos_q = 0 := ok.countsA.ring.2.2.2.2.2 empty
        rw [ok.position, atZero] at before
        exact Nat.not_lt_zero k before
      rw [receiver_snapshots ok i run busy pub, wr, slot_edge, ite_eq_left rfl,
        Store.word_write _ _ _ _ _ _ (by omega), Store.cell, ite_eq_right (by rw [run]; decide),
        ite_eq_right (fun h => take h.1)]
      exact partial_ k before
  · have reset : i.rst = 1 := (by decide : ∀ x : BitVec 1, x ≠ 0 → x = 1) _ run
    have cleared := Ctrl.flush_recovers (controlOf s) (command s i) (Or.inl reset)
    have zero := congrArg (fun o : Ctrl.Out => o.next.fill) cleared
    change (step s i).1.fill = 0 at zero
    rw [zero] at before
    exact False.elim (Nat.not_lt_zero k before)

theorem reachable (traffic : List Inputs) :
    ∃ pa pb, Phase.Invariant (after initial traffic) pa pb ∧ Partial (after initial traffic) := by
  suffices go : ∀ (s : State) (pa pb : List (BitVec 4)), Phase.Invariant s pa pb → Partial s →
      ∃ a b, Phase.Invariant (after s traffic) a b ∧ Partial (after s traffic)
    from go initial [] [] Phase.initial_ok (fun k h => False.elim (Nat.not_lt_zero k h))
  induction traffic with
  | nil => exact fun _ a b ok p => ⟨a,b,ok,p⟩
  | cons i tail ih => exact fun s pa pb ok p => ih _ _ _ (Phase.advance s i pa pb ok) (partial_next i ok p)

/-- All 8,320 bits of each published slot are the two reference science frames,
    including both headers, all 256 indexed detector counts, and both polynomial trailers. -/
theorem published_image {s : State} {pa pb : List (BitVec 4)} (ok : Phase.Invariant s pa pb)
    (partial_ : Partial s) (i : Inputs) (pub : (outcome s i).publish = 1) :
    slot (step s i).1 s.wr = Store.pack 130 (reference s) := by
  obtain ⟨take, finalWord⟩ := (Phase.motion i ok).2.2.2 pub
  obtain ⟨run, _⟩ := (Phase.motion i ok).2.2.1 take
  apply Store.words_ext (n := 130)
  intro k hk
  rw [slot_edge, ite_eq_left rfl, Store.word_write _ _ _ _ _ _ hk, Store.word_pack _ _ _ hk,
    Store.cell, ite_eq_right (by rw [run]; decide)]
  by_cases last : s.fill.toNat = k
  · rw [ite_eq_left ⟨take,last⟩, ← last]
    exact Phase.admitted_pair ok i take
  · rw [ite_eq_right (fun h => last h.2)]
    apply partial_ k
    rw [finalWord] at last ⊢
    change 129 ≠ k at last
    change k < 129
    omega

theorem reachable_publication (traffic : List Inputs) (i : Inputs)
    (pub : (outcome (after initial traffic) i).publish = 1) :
    let s := after initial traffic
    published s i = [Store.pack 130 (reference s)] := by
  obtain ⟨_, _, ok, partial_⟩ := reachable traffic
  dsimp only
  simp only [published, Ctrl.marks, ite_eq_left pub, List.map_cons, List.map_nil,
    published_image ok partial_ i pub]

end Duplex.Packet
