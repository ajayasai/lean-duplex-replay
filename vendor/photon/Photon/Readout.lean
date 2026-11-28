import Photon.Snapshots

namespace Photon.Readout

/-- Reference word number zero is the header. Numbers 1 through 128 encode the
    counters in ascending bin order with the index carried independently in the word. -/
def body (image : Image) (metadata : BitVec 28) (n : Nat) : BitVec 32 :=
  if n = 0 then 4#4 ++ metadata
  else 0x80#8 ++ BitVec.ofNat 7 (n - 1) ++ readBin image (n - 1)

/-- The CRC of a mathematical list of frame words, starting from an independent seed. -/
def digest (image : Image) (metadata : BitVec 28) (n : Nat) : BitVec 16 :=
  ((List.range n).map (body image metadata)).foldl crcStep 0xffff

def expected (image : Image) (metadata : BitVec 28) (n : Nat) : BitVec 32 :=
  if n = 129 then 0xc000#16 ++ digest image metadata 129 else body image metadata n

def frame (image : Image) (metadata : BitVec 28) : List (BitVec 32) :=
  (List.range 130).map (expected image metadata)

theorem frame_length (image : Image) (metadata : BitVec 28) : (frame image metadata).length = 130 := by
  simp [frame]

private theorem digest_zero (p m) : digest p m 0 = 0xffff := rfl

private theorem digest_next (im m n) : digest im m (n + 1) =
    crcStep (digest im m n) (body im m n) := by
  simp [digest, List.range_succ, List.foldl_append]

/-- The saved CRC is a function of the current sealed image and stream position.
    This predicate relates the physical CRC register to a frame-level list fold. -/
def consistent (s : State) : Prop :=
  s.crc_q = digest (bank s s.rd_q) (frameMeta s s.rd_q) s.pos_q.toNat

theorem initial_consistent : consistent initial := rfl

private theorem bin_index (p : BitVec 8) (h : p ≠ 0) (bound : p ≤ 128) :
    ((p.extractLsb' 0 7 - 1).toNat = p.toNat - 1) ∧
      (p - 1).setWidth 7 = BitVec.ofNat 7 (p.toNat - 1) ∧ p.toNat ≠ 0 ∧ p ≠ 129 := by
  decide +revert

private theorem body_word (s : State) (bound : s.pos_q ≤ 128) :
    streamWord s = body (bank s s.rd_q) (frameMeta s s.rd_q) s.pos_q.toNat := by
  by_cases z : s.pos_q = 0
  · simp [streamWord, formatWord, body, z]
  · obtain ⟨index, field, nz, nonTrailer⟩ := bin_index s.pos_q z bound
    simp only [streamWord, formatWord, body, ite_eq_right z, ite_eq_right nonTrailer, ite_eq_left bound,
      ite_eq_right nz, index, field]

private theorem numeric (p : BitVec 8) (bound : p ≤ 129) (nt : p ≠ 129) :
    p < 129 ∧ p ≤ 128 ∧ (p + 1).toNat = p.toNat + 1 ∧ p.toNat ≠ 129 := by decide +revert

private def inputOf (i : Inputs) : Ring.Input := ⟨i.rst, i.in_valid, i.cut, i.out_ready⟩

private theorem nonflush (s : State) (i : Inputs) (h : Ring.legal (ringOf s)) (run : i.rst = 0) :
    ¬flushing s i := by
  obtain ⟨w, r, c, p, _, _⟩ := h
  change s.wr_q ≠ 3 at w
  change s.rd_q ≠ 3 at r
  change s.count_q ≠ 3 at c
  change s.pos_q ≤ 129 at p
  have within : ∀ x : BitVec 8, x ≤ 129 → ¬ x > 129 := by decide
  exact fun bad => bad.elim (fun x => x run) (fun rest => rest.elim w (fun t => t.elim r (fun u => u.elim c (within _ p))))

private theorem queue_next (s : State) (i : Inputs) :
    ringOf (step s i).1 = Ring.next (ringCtl s i) := rfl

private theorem valid_pending (s : State) (i : Inputs) (h : Ring.legal (ringOf s))
    (run : i.rst = 0) (occupied : s.count_q ≠ 0) : (ringCtl s i).2.1 = 1 := by
  exact (Ring.stream_progress (ringOf s) (inputOf i) h run occupied).1

/-- The wire word offered at a legal occupied position exactly equals its reference list entry.
    In particular, the trailer at 129 carries the fold of all 129 preceding frame words. -/
theorem offered_frame_word (s : State) (i : Inputs) (h : Ring.legal (ringOf s))
    (run : i.rst = 0) (occupied : s.count_q ≠ 0) (good : consistent s) :
    (step s i).2.out_valid = 1 ∧ (step s i).2.out_word =
      expected (bank s s.rd_q) (frameMeta s s.rd_q) s.pos_q.toNat := by
  have v := valid_pending s i h run occupied
  refine ⟨v, ?_⟩
  change (if (ringCtl s i).2.1 = 1 then streamWord s else 0) = _
  rw [ite_eq_left v]
  by_cases last : s.pos_q = 129
  · unfold consistent at good
    rw [last] at good
    simp [streamWord, last, expected, formatWord, good]
  · have lim : s.pos_q ≤ 129 := h.2.2.2.1
    obtain ⟨_, bound, _, norm⟩ := numeric s.pos_q lim last
    simpa only [expected, ite_eq_right norm] using body_word s bound

/-- Data used to compute the CRC prefix survives a non-retiring edge, even while acquisition
    updates a different bank. The storage isolation proof provides this fact at the chip boundary. -/
def kept (s n : State) : Prop :=
  bank n n.rd_q = bank s s.rd_q ∧ frameMeta n n.rd_q = frameMeta s s.rd_q

private theorem idle_ring (s : State) (i : Inputs)
    (empty : s.count_q = 0) :
    (ringCtl s i).2.1 = 0 ∧ Ring.didPop (ringCtl s i) = 0 ∧ (step s i).1.pos_q = 0 := by
  change (ringCtl s i).2.1 = 0 ∧ Ring.didPop (ringCtl s i) = 0 ∧ (Ring.next (ringCtl s i)).pos = 0
  simp only [Ring.didPop, Ring.next, ringCtl, ringStep, empty]
  bv_checked

/-- Prefix invariant advances by exactly one list element on a data transfer and by none
    while stalled. A reset or trailer handshake starts the next checksum at FFFF. -/
theorem consistent_next (s : State) (i : Inputs) (h : Ring.legal (ringOf s))
    (good : consistent s)
    (retained : i.rst = 0 → s.count_q ≠ 0 → Ring.didPop (ringCtl s i) ≠ 1 →
      kept s (step s i).1) : consistent (step s i).1 := by
  let n := (step s i).1
  change n.crc_q = digest (bank n n.rd_q) (frameMeta n n.rd_q) n.pos_q.toNat
  have crcUpdate : n.crc_q = (if flushing s i then 0xffff else
      if Ring.didPop (ringCtl s i) = 1 then 0xffff else
      if (ringCtl s i).2.1 = 1 ∧ i.out_ready = 1 then crcStep s.crc_q (streamWord s) else s.crc_q) := rfl
  by_cases run : i.rst = 0
  · have live := nonflush s i h run
    rw [crcUpdate, ite_eq_right live]
    by_cases idle : s.count_q = 0
    · obtain ⟨v, noPop, nextPos⟩ := idle_ring s i idle
      have oldPos : s.pos_q = 0 := h.2.2.2.2.2 idle
      change n.pos_q = 0 at nextPos
      unfold consistent at good
      simpa [v, noPop, nextPos, oldPos, digest_zero] using good
    · obtain ⟨v, retires, stalled, moved⟩ := Ring.stream_progress (ringOf s) (inputOf i) h run idle
      change (ringCtl s i).2.1 = 1 at v
      change Ring.didPop (ringCtl s i) = 1 ↔ i.out_ready = 1 ∧ s.pos_q = 129 at retires
      by_cases done_ : Ring.didPop (ringCtl s i) = 1
      · have nextPos : n.pos_q = 0 := by
          change (Ring.next (ringCtl s i)).pos = 0
          simp only [Ring.didPop, Ring.next, ringCtl, ringStep] at done_ ⊢
          bv_checked
        simp [done_, nextPos, digest_zero]
      · obtain ⟨mem, tag⟩ := retained run idle done_
        rw [ite_eq_right done_, mem, tag]
        by_cases send : i.out_ready = 1
        · have last : s.pos_q ≠ 129 := fun hz => done_ (retires.mpr ⟨send, hz⟩)
          obtain ⟨lt, le, plus, _⟩ := numeric s.pos_q h.2.2.2.1 last
          have nextPos : n.pos_q = s.pos_q + 1 := (moved ⟨send, lt⟩).2.2
          rw [ite_eq_left ⟨v, send⟩, nextPos, plus, digest_next, body_word s le, good]
        · have zero := (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ send
          have nextPos : n.pos_q = s.pos_q := (stalled zero).2
          rw [ite_eq_right fun hs => send hs.2, nextPos]
          exact good
  · have reset := (by decide : ∀ x : BitVec 1, x ≠ 0 → x = 1) _ run
    have r := Ring.flush_controls (ringOf s) (inputOf i) (Or.inl reset)
    change ringCtl s i = _ at r
    have nextPos : n.pos_q = 0 := by change (Ring.next (ringCtl s i)).pos = 0; rw [r]; rfl
    have f : flushing s i := Or.inl run
    simp [crcUpdate, f, nextPos, digest_zero]

/-- The retained-image part of the bank protocol, factored out of the serializer proof. -/
abbrev Protected := ∀ (s : State) (i : Inputs), Ring.legal (ringOf s) → i.rst = 0 →
  s.count_q ≠ 0 → Ring.didPop (ringCtl s i) ≠ 1 → kept s (step s i).1

def follow (s : State) (traffic : List Inputs) : State :=
  traffic.foldl (fun s i => (step s i).1) s

private theorem next_legal (s : State) (i : Inputs) (h : Ring.legal (ringOf s)) :
    Ring.legal (ringOf (step s i).1) := Ring.legal_next (ringOf s) (inputOf i) h

theorem consistent_follow (protected_ : Protected) (s : State) (traffic : List Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) :
    Ring.legal (ringOf (follow s traffic)) ∧ consistent (follow s traffic) := by
  induction traffic generalizing s with
  | nil => exact ⟨h, good⟩
  | cons i rest ih =>
    exact ih _ (next_legal s i h) (consistent_next s i h good (protected_ s i h))

private theorem occupied_next (s : State) (i : Inputs) (h : Ring.legal (ringOf s))
    (run : i.rst = 0) (pending : s.count_q ≠ 0) (noPop : Ring.didPop (ringCtl s i) ≠ 1) :
    (step s i).1.count_q ≠ 0 := by
  change (Ring.next (ringCtl s i)).count ≠ 0
  simp only [Ring.legal, ringOf, Ring.next, ringCtl, Ring.didPop, ringStep, Ring.effectCount] at *
  bv_checked

private theorem same_word_when_stalled (protected_ : Protected) (s : State) (i j : Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) (run : i.rst = 0)
    (pending : s.count_q ≠ 0) (stall : i.out_ready = 0) (nextRun : j.rst = 0) :
    let n := (step s i).1
    (step n j).2.out_valid = 1 ∧ (step n j).2.out_word = (step s i).2.out_word := by
  let n := (step s i).1
  obtain ⟨_, retire, stay, _⟩ := Ring.stream_progress (ringOf s) (inputOf i) h run pending
  change Ring.didPop (ringCtl s i) = 1 ↔ i.out_ready = 1 ∧ s.pos_q = 129 at retire
  have noPop : Ring.didPop (ringCtl s i) ≠ 1 := fun x => by
    have wrong := (retire.mp x).1
    rw [stall] at wrong
    contradiction
  have pos : n.pos_q = s.pos_q := (stay stall).2
  obtain ⟨mem, tag⟩ := protected_ s i h run pending noPop
  have now := offered_frame_word s i h run pending good
  have afterWord := offered_frame_word n j (next_legal s i h) nextRun (occupied_next s i h run pending noPop)
    (consistent_next s i h good (protected_ s i h))
  exact ⟨afterWord.1, by rw [now.2, afterWord.2, pos, mem, tag]⟩

private theorem frame_drop (p : Image) (m : BitVec 28) (k : Nat) (bound : k < 130) :
    (frame p m).drop k = expected p m k :: (frame p m).drop (k+1) := by
  have ix : k < (frame p m).length := by simpa only [frame_length] using bound
  rw [List.drop_eq_getElem_cons ix]
  simp [frame]

/-- Collect transferred pins through and including the first accepted trailer. The Boolean
    flags whether the supplied prefix actually reached that trailer. -/
def untilRetire (s : State) : List Inputs → List (BitVec 32) × Bool
  | [] => ([], false)
  | i :: rest =>
    let sample := step s i
    let sent := if sample.2.out_valid = 1 ∧ i.out_ready = 1 then [sample.2.out_word] else []
    if Ring.didPop (ringCtl s i) = 1 then (sent, true) else
      let tail := untilRetire sample.1 rest
      (sent ++ tail.1, tail.2)

/-- When a front frame finishes, its transferred words are exactly the reference frame
    suffix that was pending at the start. It may experience arbitrary receiver stalls,
    captures and seals in other banks. -/
theorem completed_suffix (protected_ : Protected) (s : State) (traffic : List Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) (pending : s.count_q ≠ 0)
    (active : ∀ i ∈ traffic, i.rst = 0) (finished : (untilRetire s traffic).2 = true) :
    (untilRetire s traffic).1 = (frame (bank s s.rd_q) (frameMeta s s.rd_q)).drop s.pos_q.toNat := by
  induction traffic generalizing s with
  | nil => simp [untilRetire] at finished
  | cons i rest ih =>
    let n := (step s i).1
    let p := bank s s.rd_q
    let m := frameMeta s s.rd_q
    have run : i.rst = 0 := active i (by simp)
    obtain ⟨v, word⟩ := offered_frame_word s i h run pending good
    obtain ⟨_, retires, stalled, moved⟩ := Ring.stream_progress (ringOf s) (inputOf i) h run pending
    change Ring.didPop (ringCtl s i) = 1 ↔ i.out_ready = 1 ∧ s.pos_q = 129 at retires
    by_cases pop : Ring.didPop (ringCtl s i) = 1
    · obtain ⟨ready, last⟩ := retires.mp pop
      have dropAll : (frame p m).drop 130 = [] := List.drop_eq_nil_of_le (by rw [frame_length]; exact Nat.le_refl _)
      change (untilRetire s (i :: rest)).1 = (frame p m).drop s.pos_q.toNat
      simp only [untilRetire, pop, ite_true, v, ready, and_self, word, last]
      change [expected p m 129] = (frame p m).drop 129
      rw [frame_drop p m 129 (by decide), dropAll]
    · have tailDone : (untilRetire n rest).2 = true := by
        simpa only [untilRetire, ite_eq_right pop] using finished
      have more := ih n (next_legal s i h) (consistent_next s i h good (protected_ s i h))
        (occupied_next s i h run pending pop) (fun j hj => active j (List.mem_cons_of_mem _ hj)) tailDone
      obtain ⟨mem, tag⟩ := protected_ s i h run pending pop
      change bank n n.rd_q = p at mem
      change frameMeta n n.rd_q = m at tag
      rw [mem, tag] at more
      simp only [untilRetire, ite_eq_right pop, v, true_and, word]
      change (if i.out_ready = 1 then [expected p m s.pos_q.toNat] else []) ++
        (untilRetire n rest).1 = (frame p m).drop s.pos_q.toNat
      rw [more]
      by_cases send : i.out_ready = 1
      · have nonTrailer : s.pos_q ≠ 129 := fun last => pop (retires.mpr ⟨send, last⟩)
        obtain ⟨lt, _, norm, _⟩ := numeric s.pos_q h.2.2.2.1 nonTrailer
        have pos : n.pos_q = s.pos_q + 1 := (moved ⟨send, lt⟩).2.2
        have bounded : s.pos_q.toNat < 130 := (by decide : ∀ t : BitVec 8, t < 129 → t.toNat < 130) _ lt
        simp only [ite_eq_left send, pos, norm, List.singleton_append]
        exact (frame_drop p m _ bounded).symm
      · have z := (by decide : ∀ b : BitVec 1, b ≠ 1 → b = 0) _ send
        have pos : n.pos_q = s.pos_q := (stalled z).2
        simp only [ite_eq_right send, List.nil_append, pos]

private theorem storage_protected : Protected := by
  intro s i ok run pending notRetiring
  have noPop := (by decide : ∀ x : BitVec 1, x ≠ 1 → x = 0) _ notRetiring
  exact reader_holds s i ok run pending noPop

/-- All reachable states have a legal bank ring and the exact sealed-frame CRC prefix. -/
theorem reachable_consistent (traffic : List Inputs) :
    Ring.legal (ringOf (follow initial traffic)) ∧ consistent (follow initial traffic) :=
  consistent_follow storage_protected initial traffic Ring.empty_legal initial_consistent

theorem stalled_word_stable (s : State) (i j : Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) (run : i.rst = 0)
    (pending : s.count_q ≠ 0) (stall : i.out_ready = 0) (nextRun : j.rst = 0) :
    let n := (step s i).1
    (step n j).2.out_valid = 1 ∧ (step n j).2.out_word = (step s i).2.out_word :=
  same_word_when_stalled storage_protected s i j h good run pending stall nextRun

/-- From a pending header, the first completed frame is exactly one tagged header, 128
    indexed payload words and one CRC trailer, for every capture pattern and stall schedule. -/
theorem complete_frame (s : State) (traffic : List Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) (pending : s.count_q ≠ 0)
    (header : s.pos_q = 0) (active : ∀ i ∈ traffic, i.rst = 0)
    (finished : (untilRetire s traffic).2 = true) :
    (untilRetire s traffic).1 = frame (bank s s.rd_q) (frameMeta s s.rd_q) := by
  simpa [header] using completed_suffix storage_protected s traffic h good pending active finished

/-- Count only cycles on which the receiver can accept a word. -/
def readyEdges : List Inputs → Nat
  | [] => 0
  | i :: rest => if i.out_ready = 1 then readyEdges rest + 1 else readyEdges rest

/-- A pending frame completes by its remaining number of ready edges. All acquisition
    fields and the spacing between receiver-ready pulses may vary freely. -/
theorem finishes_within (s : State) (traffic : List Inputs) (h : Ring.legal (ringOf s))
    (pending : s.count_q ≠ 0) (active : ∀ i ∈ traffic, i.rst = 0)
    (enough : 130 ≤ s.pos_q.toNat + readyEdges traffic) : (untilRetire s traffic).2 = true := by
  induction traffic generalizing s with
  | nil =>
    have bound : s.pos_q.toNat < 130 :=
      (by decide : ∀ p : BitVec 8, p ≤ 129 → p.toNat < 130) _ h.2.2.2.1
    simp only [readyEdges, Nat.add_zero] at enough
    omega
  | cons i rest ih =>
    let n := (step s i).1
    have run := active i (by simp)
    obtain ⟨_, retires, stalled, moved⟩ := Ring.stream_progress (ringOf s) (inputOf i) h run pending
    change Ring.didPop (ringCtl s i) = 1 ↔ i.out_ready = 1 ∧ s.pos_q = 129 at retires
    by_cases pop : Ring.didPop (ringCtl s i) = 1
    · simp only [untilRetire, pop, ite_true]
    · simp only [untilRetire, ite_eq_right pop]
      apply ih n (next_legal s i h) (occupied_next s i h run pending pop)
        (fun j hj => active j (List.mem_cons_of_mem _ hj))
      by_cases take : i.out_ready = 1
      · have nt : s.pos_q ≠ 129 := fun last => pop (retires.mpr ⟨take, last⟩)
        obtain ⟨lt, _, plus, _⟩ := numeric s.pos_q h.2.2.2.1 nt
        have pos : n.pos_q = s.pos_q + 1 := (moved ⟨take, lt⟩).2.2
        rw [pos, plus]
        simp only [readyEdges, ite_eq_left take] at enough
        omega
      · have zero := (by decide : ∀ b : BitVec 1, b ≠ 1 → b = 0) _ take
        have pos : n.pos_q = s.pos_q := (stalled zero).2
        rw [pos]
        simpa only [readyEdges, ite_eq_right take] using enough

theorem service_within_130 (s : State) (traffic : List Inputs)
    (h : Ring.legal (ringOf s)) (good : consistent s) (pending : s.count_q ≠ 0)
    (header : s.pos_q = 0) (active : ∀ i ∈ traffic, i.rst = 0) (enough : 130 ≤ readyEdges traffic) :
    (untilRetire s traffic).2 = true ∧
      (untilRetire s traffic).1 = frame (bank s s.rd_q) (frameMeta s s.rd_q) := by
  have done_ := finishes_within s traffic h pending active (by simpa [header] using enough)
  exact ⟨done_, complete_frame s traffic h good pending header active done_⟩

end Photon.Readout
