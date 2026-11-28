import Duplex.Acquisition
import Duplex.ControlProof
import Duplex.Spec

namespace Duplex.Phase

theorem shared (s : State) (i : Inputs) : Acq.Shared (inputA s i) (inputB s i) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The packet assembler and both source serializers have a common word number, but
    distinct data and CRC state. The chronological sample lists are ghost state. -/
structure Invariant (s : State) (pa pb : List (BitVec 4)) : Prop where
  locked : Acq.Locked s.a s.b
  ctrl : Ctrl.legal (controlOf s)
  position : s.fill = s.a.pos_q
  countsA : Photon.Science.Agrees s.a pa
  countsB : Photon.Science.Agrees s.b pb
  digestA : Photon.Readout.consistent s.a
  digestB : Photon.Readout.consistent s.b

private theorem synchronized_motion (c : Ctrl.State) (q : Ctrl.Input)
    (r : Photon.Ring.State) (valid cut : BitVec 1) (ctrl : Ctrl.legal c)
    (ring : Photon.Ring.legal r) (same : c.fill = r.pos) :
    let rOut := Photon.Ring.control r ⟨q.rst,valid,cut,(Ctrl.step c q).ready⟩
    let o := Ctrl.step c {q with sv := rOut.2.1}
    o.next.fill = (Photon.Ring.next rOut).pos ∧ o.publish = Photon.Ring.didPop rOut ∧
      (o.take = 1 → q.rst = 0 ∧ r.count ≠ 0) ∧
      (o.publish = 1 → o.take = 1 ∧ c.fill = 129) := by
  simp only [Ctrl.step, Ctrl.legal, Ctrl.laneLegal, Ctrl.active, Ctrl.mask, Ctrl.occupied,
    Ctrl.offered, Ctrl.releases, Ctrl.remaining, Ctrl.initial, Photon.Ring.control,
    Photon.ringStep, Photon.Ring.next, Photon.Ring.didPop, Photon.Ring.legal] at *
  bv_checked

theorem motion {s : State} (i : Inputs) {pa pb : List (BitVec 4)} (inv : Invariant s pa pb) :
    (step s i).1.fill = (step s i).1.a.pos_q ∧
    (outcome s i).publish = Photon.Ring.didPop (Photon.ringCtl s.a (inputA s i)) ∧
    ((outcome s i).take = 1 → i.rst = 0 ∧ s.a.count_q ≠ 0) ∧
    ((outcome s i).publish = 1 → (outcome s i).take = 1 ∧ s.fill = 129) :=
  synchronized_motion (controlOf s) (ctrlInput i 0) (Photon.ringOf s.a) i.in_valid i.cut
    inv.ctrl inv.countsA.ring inv.position

private theorem crc_preserved (s : Photon.State) (i : Photon.Inputs)
    (legal : Photon.Ring.legal (Photon.ringOf s)) (old : Photon.Readout.consistent s) :
    Photon.Readout.consistent (Photon.step s i).1 := by
  apply Photon.Readout.consistent_next s i legal old
  intro run busy stays
  exact Photon.reader_holds s i legal run busy ((by decide : ∀ b : BitVec 1, b ≠ 1 → b = 0) _ stays)

theorem initial_ok : Invariant initial [] [] :=
  ⟨Acq.initial_locked, Ctrl.initial_legal, rfl, Photon.Science.initial_agrees,
    Photon.Science.initial_agrees, Photon.Readout.initial_consistent, Photon.Readout.initial_consistent⟩

theorem advance (s : State) (i : Inputs) (pa pb : List (BitVec 4)) (ok : Invariant s pa pb) :
    Invariant (step s i).1
      (Photon.Science.logStep pa (inputA s i) (captureA s i).2)
      (Photon.Science.logStep pb (inputB s i) (captureB s i).2) :=
  ⟨Acq.locked_step ok.locked (shared s i), Ctrl.legal_next _ _ ok.ctrl, (motion i ok).1,
    Photon.Science.step_agrees _ _ _ ok.countsA, Photon.Science.step_agrees _ _ _ ok.countsB,
    crc_preserved _ _ ok.countsA.ring ok.digestA, crc_preserved _ _ ok.countsB.ring ok.digestB⟩

/-- All finite top-level histories, including reset, retries, blocked writes, and simultaneous
    retirements, preserve the shared frame phase and independent acquisition science. -/
theorem reachable (traffic : List Inputs) : ∃ pa pb, Invariant (after initial traffic) pa pb := by
  suffices go : ∀ (s : State) (pa pb : List (BitVec 4)), Invariant s pa pb →
      ∃ a b, Invariant (after s traffic) a b from go initial [] [] initial_ok
  induction traffic with
  | nil => exact fun s pa pb ok => ⟨pa,pb,ok⟩
  | cons i tail ih => exact fun s pa pb ok => ih _ _ _ (advance s i pa pb ok)

/-- Every admitted word is the pair of reference frame words at the actual destination address. -/
theorem admitted_pair {s : State} {pa pb : List (BitVec 4)} (ok : Invariant s pa pb) (i : Inputs)
    (take : (outcome s i).take = 1) :
    pairWord s i =
      Photon.Readout.expected (Photon.bank s.a s.a.rd_q) (Photon.frameMeta s.a s.a.rd_q) s.fill.toNat ++
      Photon.Readout.expected (Photon.bank s.b s.b.rd_q) (Photon.frameMeta s.b s.b.rd_q) s.fill.toNat := by
  obtain ⟨run, busy⟩ := (motion i ok).2.2.1 take
  have words := Acq.paired_word ok.locked (shared s i) ok.countsA.ring run busy ok.digestA ok.digestB
  rw [ok.position]
  simpa only [pairWord, captureA, captureB, Photon.machine_refines] using words

/-- Publication is the edge on which both source trailers retire. Each CRC is the
    CCITT digest of the source frame's own header and 128 payload words. -/
theorem published_trailers {s : State} {pa pb : List (BitVec 4)} (ok : Invariant s pa pb) (i : Inputs)
    (pub : (outcome s i).publish = 1) :
    Photon.Ring.didPop (Photon.ringCtl s.a (inputA s i)) = 1 ∧
    Photon.Ring.didPop (Photon.ringCtl s.b (inputB s i)) = 1 ∧
    pairWord s i =
      (0xc000#16 ++ Photon.Readout.digest (Photon.bank s.a s.a.rd_q) (Photon.frameMeta s.a s.a.rd_q) 129) ++
      (0xc000#16 ++ Photon.Readout.digest (Photon.bank s.b s.b.rd_q) (Photon.frameMeta s.b s.b.rd_q) 129) := by
  obtain ⟨_, pop, _, align⟩ := motion i ok
  obtain ⟨take, fill⟩ := align pub
  have left := pop.symm.trans pub
  refine ⟨left, Acq.joint_controls ok.locked (shared s i) ▸ left, ?_⟩
  rw [admitted_pair ok i take, fill]
  rfl

theorem paired_seal {s : State} {pa pb : List (BitVec 4)} (ok : Invariant s pa pb) (i : Inputs)
    (run : i.rst = 0) (close : Photon.Ring.didSeal (Photon.ringCtl s.a (inputA s i)) = 1) :
    ∃ fa fb, Photon.closedFrames s.a (inputA s i) = [fa] ∧
      Photon.closedFrames s.b (inputB s i) = [fb] ∧ Acq.tag fa.2 = Acq.tag fb.2 ∧
      Acq.tag fa.2 = s.a.epoch_q ∧ Acq.Measures fa s.a (inputA s i) pa ∧
      Acq.Measures fb s.b (inputB s i) pb :=
  Acq.joint_close ok.locked (shared s i) ok.countsA ok.countsB run close

end Duplex.Phase
