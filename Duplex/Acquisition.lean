import Photon.Verification
import Photon.FrameFIFO

namespace Duplex.Acq

open Photon

/-- Only these four controls are common to the two independently sampled instruments. -/
structure Shared (a b : Photon.Inputs) : Prop where
  reset : a.rst = b.rst
  offered : a.in_valid = b.in_valid
  cut : a.cut = b.cut
  ready : a.out_ready = b.out_ready

def tag (m : BitVec 28) : BitVec 12 := m.extractLsb' 16 12

/-- Matching frame identities in the active window, all three banks and the output ring. -/
structure Locked (a b : Photon.State) : Prop where
  ring : ringOf a = ringOf b
  epoch : a.epoch_q = b.epoch_q
  tag0 : tag a.meta0_q = tag b.meta0_q
  tag1 : tag a.meta1_q = tag b.meta1_q
  tag2 : tag a.meta2_q = tag b.meta2_q

theorem initial_locked : Locked initial initial := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem joint_controls {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) : ringCtl a i = ringCtl b j := by
  change ringStep i.rst i.in_valid i.cut i.out_ready (ringOf a).wr (ringOf a).rd
    (ringOf a).count (ringOf a).pos = _
  rw [shared.reset, shared.offered, shared.cut, shared.ready, lock.ring]
  rfl

private theorem joint_flush {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) : flushing a i ↔ flushing b j := by
  change (i.rst ≠ 0 ∨ (ringOf a).wr = 3 ∨ (ringOf a).rd = 3 ∨ (ringOf a).count = 3 ∨
    (ringOf a).pos > 129) ↔ _
  rw [shared.reset, lock.ring]
  rfl

private theorem closed_tag {s : Photon.State} {i : Photon.Inputs} : tag (closingMeta s i) = s.epoch_q := by
  exact BitVec.extractLsb'_append_eq_left

private theorem next_tag {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) (k : BitVec 2) {u v : BitVec 28} (prev : tag u = tag v) :
    tag (nextMeta a i k u) = tag (nextMeta b j k v) := by
  have w : a.wr_q = b.wr_q := congrArg Ring.State.wr lock.ring
  simp only [nextMeta, joint_flush lock shared, joint_controls lock shared, w]
  split
  · rfl
  · split
    · simpa only [closed_tag] using lock.epoch
    · exact prev

theorem locked_step {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) : Locked (step a i).1 (step b j).1 := by
  refine ⟨?_, ?_, next_tag lock shared 0 lock.tag0, next_tag lock shared 1 lock.tag1,
    next_tag lock shared 2 lock.tag2⟩
  · change Ring.next (ringCtl a i) = Ring.next (ringCtl b j)
    rw [joint_controls lock shared]
  · simp only [step, joint_flush lock shared, joint_controls lock shared, lock.epoch]

theorem joint_pins {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) :
    (step a i).2.in_ready = (step b j).2.in_ready ∧
    (step a i).2.out_valid = (step b j).2.out_valid := by
  simp only [step, joint_controls lock shared, and_self, eq_self]

theorem reader_epoch {a b : Photon.State} (lock : Locked a b) :
    tag (frameMeta a a.rd_q) = tag (frameMeta b b.rd_q) := by
  have rd : a.rd_q = b.rd_q := congrArg Ring.State.rd lock.ring
  simp only [frameMeta, rd]
  split
  · exact lock.tag1
  · split
    · exact lock.tag2
    · exact lock.tag0

abbrev PairedBeat := Photon.Inputs × Photon.Inputs

def SharedTrace (traffic : List PairedBeat) : Prop := ∀ q ∈ traffic, Shared q.1 q.2

private theorem tail_shared {q : PairedBeat} {qs : List PairedBeat} (both : SharedTrace (q::qs)) :
    SharedTrace qs := fun x mem => both x (List.mem_cons_of_mem _ mem)

theorem locked_trace (a b : Photon.State) (traffic : List PairedBeat)
    (lock : Locked a b) (both : SharedTrace traffic) :
    Locked (Readout.follow a (traffic.map Prod.fst)) (Readout.follow b (traffic.map Prod.snd)) := by
  induction traffic generalizing a b with
  | nil => exact lock
  | cons q qs ih => exact ih _ _ (locked_step lock (both q (by simp))) (tail_shared both)

/-- Each independent mathematical detector history agrees with its physical acquisition state. -/
theorem independent_measurements (traffic : List PairedBeat) :
    let left := Science.replay Net.photon_frames initial [] (traffic.map Prod.fst)
    let right := Science.replay Net.photon_frames initial [] (traffic.map Prod.snd)
    Science.Agrees left.1 left.2 ∧ Science.Agrees right.1 right.2 :=
  ⟨rtl_acquisition _, rtl_acquisition _⟩

/-- One frozen plane represents its own mathematical tick history and all 128 exact bin totals. -/
def Measures (f : FrameValue) (s : Photon.State) (i : Photon.Inputs) (past : List (BitVec 4)) : Prop :=
  (f.2.extractLsb' 0 16).toNat = min 65535 (Science.beatSamples i past).length ∧
    ∀ k j, k < 8 → j < 16 → Science.represents (readBin f.1 (16*k+j))
      (Science.pairCount k j s.pairs_q s.lags_q (Science.beatSamples i past))

/-- A shared seal produces exactly one image per plane. They have the same epoch and
    their respective ticks and counters include the independently valid closing samples. -/
theorem joint_close {a b : Photon.State} {i j : Photon.Inputs} {pa pb : List (BitVec 4)}
    (lock : Locked a b) (shared : Shared i j) (left : Science.Agrees a pa) (right : Science.Agrees b pb)
    (live : i.rst = 0) (closing : Ring.didSeal (ringCtl a i) = 1) :
    ∃ fa fb, closedFrames a i = [fa] ∧ closedFrames b j = [fb] ∧
      tag fa.2 = tag fb.2 ∧ tag fa.2 = a.epoch_q ∧ Measures fa a i pa ∧ Measures fb b j pb := by
  obtain ⟨fa, alist, atag, awords⟩ := closed_frame_science a i pa left live closing
  obtain ⟨fb, blist, btag, bwords⟩ := closed_frame_science b j pb right (shared.reset ▸ live)
    (joint_controls lock shared ▸ closing)
  exact ⟨fa, fb, alist, blist, atag.trans (lock.epoch.trans btag.symm), atag, awords, bwords⟩

/-- Each word admitted to the replay input has the same position in two reference frames. -/
theorem paired_word {a b : Photon.State} {i j : Photon.Inputs} (lock : Locked a b)
    (shared : Shared i j) (legal : Ring.legal (ringOf a)) (run : i.rst = 0) (pending : a.count_q ≠ 0)
    (ca : Readout.consistent a) (cb : Readout.consistent b) :
    (Net.photon_frames a i).2.out_word ++ (Net.photon_frames b j).2.out_word =
      Readout.expected (bank a a.rd_q) (frameMeta a a.rd_q) a.pos_q.toNat ++
      Readout.expected (bank b b.rd_q) (frameMeta b b.rd_q) a.pos_q.toNat := by
  have pos : a.pos_q = b.pos_q := congrArg Ring.State.pos lock.ring
  have count : a.count_q = b.count_q := congrArg Ring.State.count lock.ring
  rw [edge_refines, edge_refines, (Readout.offered_frame_word a i legal run pending ca).2,
    (Readout.offered_frame_word b j (lock.ring ▸ legal) (shared.reset ▸ run) (count ▸ pending) cb).2, pos]

/-- Accepted pairs up through the first core trailer. A stalls both cores as one unit. -/
def collect (a b : Photon.State) : List PairedBeat → List (BitVec 64) × Bool
  | [] => ([], false)
  | q :: qs =>
    let left := Net.photon_frames a q.1
    let right := Net.photon_frames b q.2
    let sent := left.2.out_valid = 1 ∧ q.1.out_ready = 1
    let words := if sent then [left.2.out_word ++ right.2.out_word] else []
    if Ring.didPop (ringCtl a q.1) = 1 then (words,true) else
      let tail := collect left.1 right.1 qs
      (words ++ tail.1,tail.2)

private theorem collect_zip (a b : Photon.State) (traffic : List PairedBeat)
    (lock : Locked a b) (both : SharedTrace traffic) :
    let left := Readout.untilRetire a (traffic.map Prod.fst)
    let right := Readout.untilRetire b (traffic.map Prod.snd)
    collect a b traffic = (List.zipWith (fun x y => x ++ y) left.1 right.1, left.2) := by
  induction traffic generalizing a b with
  | nil => rfl
  | cons q qs ih =>
    have shared := both q (by simp)
    have ctrl := joint_controls lock shared
    have valid := (joint_pins lock shared).2
    have tail := ih _ _ (locked_step lock shared) (tail_shared both)
    simp only [collect, edge_refines, List.map_cons, Readout.untilRetire, tail,
      ctrl, valid, shared.ready]
    by_cases popped : Ring.didPop (ringCtl b q.2) = 1 <;>
      by_cases sent : (step b q.2).2.out_valid = 1 ∧ q.2.out_ready = 1 <;>
        simp only [popped, sent, true_and, ite_true, ite_false, List.nil_append,
          List.singleton_append, List.zipWith]

private theorem same_ready (traffic : List PairedBeat) (both : SharedTrace traffic) :
    Readout.readyEdges (traffic.map Prod.fst) = Readout.readyEdges (traffic.map Prod.snd) := by
  induction traffic with
  | nil => rfl
  | cons q qs ih => simp only [List.map_cons, Readout.readyEdges, (both q (by simp)).ready, ih (tail_shared both)]

/-- 130 ready edges from an occupied header deliver exactly two complete, independently
    checksummed science frames in wire order, for arbitrary acquisition traffic and stalls. -/
theorem paired_frame_service (a b : Photon.State) (traffic : List PairedBeat)
    (lock : Locked a b) (both : SharedTrace traffic) (legal : Ring.legal (ringOf a))
    (ca : Readout.consistent a) (cb : Readout.consistent b) (pending : a.count_q ≠ 0)
    (header : a.pos_q = 0) (run : ∀ q ∈ traffic, q.1.rst = 0)
    (enough : 130 ≤ Readout.readyEdges (traffic.map Prod.fst)) :
    collect a b traffic = (List.zipWith (fun x y => x ++ y)
      (Readout.frame (bank a a.rd_q) (frameMeta a a.rd_q))
      (Readout.frame (bank b b.rd_q) (frameMeta b b.rd_q)), true) := by
  have runA : ∀ i ∈ traffic.map Prod.fst, i.rst = 0 := by
    intro i mem; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem; exact run q hq
  have runB : ∀ i ∈ traffic.map Prod.snd, i.rst = 0 := by
    intro i mem; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem; exact (both q hq).reset ▸ run q hq
  have pos : a.pos_q = b.pos_q := congrArg Ring.State.pos lock.ring
  have count : a.count_q = b.count_q := congrArg Ring.State.count lock.ring
  obtain ⟨doneA, wordsA⟩ := Readout.service_within_130 a _ legal ca pending header runA enough
  obtain ⟨_, wordsB⟩ := Readout.service_within_130 b _ (lock.ring ▸ legal) cb (count ▸ pending)
    (pos ▸ header) runB (same_ready traffic both ▸ enough)
  rw [collect_zip a b traffic lock both, doneA, wordsA, wordsB]

end Duplex.Acq
