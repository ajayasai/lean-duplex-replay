import Photon.Acquisition
import Photon.Snapshots

namespace Photon

/-- All sampled content in one sealed frame, independent of its physical bank address. -/
abbrev FrameValue := Image × BitVec 28

def frameAt (s : State) (id : BitVec 2) : FrameValue := (bank s id, frameMeta s id)

def queuedFrames (s : State) : List FrameValue :=
  (Ring.waiting s.rd_q s.count_q).map (frameAt s)

def retiredFrames (s : State) (i : Inputs) : List FrameValue :=
  (Ring.drained (ringOf s) (ringCtl s i)).map (frameAt s)

def closedFrames (s : State) (i : Inputs) : List FrameValue :=
  (Ring.sealed (ringOf s) (ringCtl s i)).map (frameAt (step s i).1)

private def survivors (rd count : BitVec 2) (pop : BitVec 1) :=
  let old := Ring.waiting rd count
  if pop = 1 then old.tail else old

private theorem split_queue (rd count : BitVec 2) (pop : BitVec 1) (hr : rd ≠ 3)
    (hc : count ≠ 3) (occupied : pop = 1 → count ≠ 0) :
    (if pop = 1 then [rd] else []) ++ survivors rd count pop = Ring.waiting rd count ∧
      ∀ id ∈ survivors rd count pop, id ∈ Ring.waiting rd count ∧ (pop = 1 → id ≠ rd) := by
  decide +revert

/-- On one clock edge, lifting the address FIFO to complete before/after frame values
    preserves the exact order even when the old reader's bank is immediately reused. -/
theorem frame_value_edge (s : State) (i : Inputs) (legal : Ring.legal (ringOf s)) (run : i.rst = 0) :
    retiredFrames s i ++ queuedFrames (step s i).1 = queuedFrames s ++ closedFrames s i := by
  let q := ringCtl s i
  let pop := Ring.drained (ringOf s) q
  let keep := survivors s.rd_q s.count_q (Ring.didPop q)
  let push := Ring.sealed (ringOf s) q
  let next := (step s i).1
  have occupied : Ring.didPop q = 1 → s.count_q ≠ 0 := by
    simp only [q, Ring.didPop, ringCtl, ringStep]
    bv_checked
  obtain ⟨parts, member⟩ := split_queue s.rd_q s.count_q (Ring.didPop q) legal.2.1 legal.2.2.1 occupied
  change pop ++ keep = Ring.waiting s.rd_q s.count_q at parts
  have motion := Ring.edge_fifo (ringOf s) (ringInput i) legal run
  change pop ++ Ring.waiting next.rd_q next.count_q = Ring.waiting s.rd_q s.count_q ++ push at motion
  rw [← parts, List.append_assoc] at motion
  have suffix := List.append_cancel_left motion
  have held : keep.map (frameAt next) = keep.map (frameAt s) := by
    apply List.map_congr_left
    intro id hin
    obtain ⟨before, survives⟩ := member id hin
    obtain ⟨image, data⟩ := queued_snapshot_holds s i id legal run before survives
    exact Prod.ext image data
  change pop.map (frameAt s) ++ (Ring.waiting next.rd_q next.count_q).map (frameAt next) =
    (Ring.waiting s.rd_q s.count_q).map (frameAt s) ++ push.map (frameAt next)
  rw [suffix, List.map_append, held, ← List.append_assoc, ← List.map_append, parts]

/-- Ordered lists of retired snapshots, still-pending snapshots, and newly closed snapshots. -/
def frameTrace (s : State) : List Inputs → List FrameValue × List FrameValue × List FrameValue
  | [] => ([], queuedFrames s, [])
  | i :: rest =>
    let t := frameTrace (step s i).1 rest
    (retiredFrames s i ++ t.1, t.2.1, closedFrames s i ++ t.2.2)

/-- Exact content conservation for any reset-free interval beginning in any legal state. -/
theorem ordered_frame_values (s : State) (traffic : List Inputs) (legal : Ring.legal (ringOf s))
    (active : ∀ i ∈ traffic, i.rst = 0) :
    let t := frameTrace s traffic
    t.1 ++ t.2.1 = queuedFrames s ++ t.2.2 := by
  induction traffic generalizing s with
  | nil => simp [frameTrace]
  | cons i rest ih =>
    let t := frameTrace (step s i).1 rest
    have head := frame_value_edge s i legal (active i (by simp))
    have nextLegal : Ring.legal (ringOf (step s i).1) := by
      rw [ring_edge]
      exact Ring.legal_next (ringOf s) (ringInput i) legal
    have tail : t.1 ++ t.2.1 = queuedFrames (step s i).1 ++ t.2.2 :=
      ih _ nextLegal fun j hj => active j (List.mem_cons_of_mem _ hj)
    change (retiredFrames s i ++ t.1) ++ t.2.1 = queuedFrames s ++ (closedFrames s i ++ t.2.2)
    rw [List.append_assoc, tail, ← List.append_assoc, head, List.append_assoc]

/-- The old writer freezes the previous epoch and the clipped completed-window length.
    The input selects the masks of the next window on the same accepting edge. -/
theorem closed_metadata (s : State) (i : Inputs) (legal : Ring.legal (ringOf s)) (run : i.rst = 0)
    (closing : Ring.didSeal (ringCtl s i) = 1) :
    frameMeta (step s i).1 s.wr_q = closingMeta s i ∧
    (step s i).1.pairs_q = i.next_pairs ∧ (step s i).1.lags_q = i.next_lags ∧
    (step s i).1.epoch_q = s.epoch_q + 1 := by
  have good := legal_running s i legal run
  have ids : ∀ x : BitVec 2, x ≠ 3 → x = 0 ∨ x = 1 ∨ x = 2 := by decide
  refine ⟨?_, by simp only [step, good, closing, ite_false, ite_true, and_self]⟩
  change (if s.wr_q = 1 then nextMeta s i 1 s.meta1_q else if s.wr_q = 2 then
      nextMeta s i 2 s.meta2_q else nextMeta s i 0 s.meta0_q) = _
  rcases ids s.wr_q legal.1 with h | h | h <;> simp [h, nextMeta, good, closing]

/-- Every image entering the value FIFO encodes all 128 mathematical counts and the
    actual accepted-sample length, including any samples on the closing edge. -/
theorem closed_frame_science (s : State) (i : Inputs) (past : List (BitVec 4))
    (ok : Science.Agrees s past) (run : i.rst = 0) (closing : Ring.didSeal (ringCtl s i) = 1) :
    ∃ f, closedFrames s i = [f] ∧ f.2.extractLsb' 16 12 = s.epoch_q ∧
      (f.2.extractLsb' 0 16).toNat = min 65535 (Science.beatSamples i past).length ∧
      ∀ k j, k < 8 → j < 16 → Science.represents (readBin f.1 (16*k+j))
        (Science.pairCount k j s.pairs_q s.lags_q (Science.beatSamples i past)) := by
  have fields := (closed_metadata s i ok.ring run closing).1
  obtain ⟨ticks, bins⟩ := Science.completed_window s i past ok (legal_running s i ok.ring run) closing
  refine ⟨frameAt (step s i).1 s.wr_q, ?_, ?_, ?_, bins⟩
  · simp [closedFrames, Ring.sealed, closing, ringOf]
  · change (frameMeta (step s i).1 s.wr_q).extractLsb' 16 12 = _
    rw [fields, closingMeta]
    bv_checked
  · change ((frameMeta (step s i).1 s.wr_q).extractLsb' 0 16).toNat = _
    rw [fields, closingMeta, BitVec.extractLsb'_append_eq_right]
    exact ticks

end Photon
