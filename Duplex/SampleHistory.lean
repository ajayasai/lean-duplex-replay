import Duplex.Phase
import Duplex.Refinement

namespace Duplex.SampleHistory

abbrev Ticks := List (BitVec 4)
abbrev Histories := Ticks × Ticks

/-- Add the two present samples in bus order. The most recent sample is at the head. -/
def sample (past : Ticks) (v0 v1 : BitVec 1) (m0 m1 : BitVec 4) : Ticks :=
  let middle := if v0 = 1 then m0 :: past else past
  if v1 = 1 then m1 :: middle else middle

/-- An external observer updates both open-window histories from one public handshake.
    The lists clear on reset or accepted cut. An absent lane or blocked beat contributes no ticks. -/
def record (prev : Histories) (edge : Inputs × Pins) : Histories :=
  let (i,pins) := edge
  if i.rst = 1 then ([],[])
  else if i.in_valid = 1 ∧ pins.in_ready = 1 then
    if i.cut = 1 then ([],[]) else
      (sample prev.1 i.a_v0 i.a_v1 i.a_m0 i.a_m1, sample prev.2 i.b_v0 i.b_v1 i.b_m0 i.b_m1)
  else prev

def replay (prev : Histories) (ins : List Inputs) (outs : List Pins) : Histories :=
  (ins.zip outs).foldl record prev

private theorem record_step (s : State) (i : Inputs) (h : Histories) (ok : Phase.Invariant s h.1 h.2) :
    record h (i,(step s i).2) =
      (Photon.Science.logStep h.1 (inputA s i) (captureA s i).2,
       Photon.Science.logStep h.2 (inputB s i) (captureB s i).2) := by
  have b : (captureB s i).2.in_ready = (step s i).2.in_ready :=
    (Acq.joint_pins ok.locked (Phase.shared s i)).1.symm
  simp only [record, Photon.Science.logStep, inputA, inputB, b]
  change (if i.rst = 1 then _ else if i.in_valid = 1 ∧ (step s i).2.in_ready = 1 then _ else _) =
    ((if i.rst = 1 then _ else if i.in_valid = 1 ∧ (step s i).2.in_ready = 1 then _ else _),
     (if i.rst = 1 then _ else if i.in_valid = 1 ∧ (step s i).2.in_ready = 1 then _ else _))
  by_cases reset : i.rst = 1 <;> simp only [reset, ite_true, ite_false]
  by_cases accepted : i.in_valid = 1 ∧ (step s i).2.in_ready = 1 <;> simp only [accepted, ite_false]
  by_cases cut : i.cut = 1 <;> simp only [cut, ite_true, ite_false] <;> rfl

theorem trace (s : State) (h : Histories) (traffic : List Inputs) (ok : Phase.Invariant s h.1 h.2) :
    let result := observe step s traffic
    let logs := replay h traffic result.2
    Phase.Invariant result.1 logs.1 logs.2 := by
  induction traffic generalizing s h with
  | nil => exact ok
  | cons i rest ih =>
    let pins := (step s i).2
    let next := (step s i).1
    have advance : Phase.Invariant next (record h (i,pins)).1 (record h (i,pins)).2 := by
      rw [show record h (i,pins) = _ from record_step s i h ok]
      exact Phase.advance s i h.1 h.2 ok
    exact ih next (record h (i,pins)) advance

/-- For every RTL trace, both complete open-window sequences are calculated solely
    from sampled top-level input and output pins. The physical ticks, history, bins
    and paired-frame phase satisfy the invariant for precisely those sequences. -/
theorem rtl_histories (traffic : List Inputs) :
    let result := observe Net.duplex_replay initial traffic
    let logs := replay ([],[]) traffic result.2
    Phase.Invariant result.1 logs.1 logs.2 := by
  rw [trace_refines]
  exact trace initial ([],[]) traffic Phase.initial_ok

/-- Each physical active bin represents the exact clipped count and overflow for
    its own externally reconstructed detector history, after any finite pin history. -/
theorem rtl_active_bins (traffic : List Inputs) (k j : Nat) (lag : k < 8) (pair : j < 16) :
    let result := observe Net.duplex_replay initial traffic
    let logs := replay ([],[]) traffic result.2
    let a := result.1.a
    let b := result.1.b
    Photon.Science.represents (Photon.readBin (Photon.bank a a.wr_q) (16*k+j))
        (Photon.Science.pairCount k j a.pairs_q a.lags_q logs.1) ∧
    Photon.Science.represents (Photon.readBin (Photon.bank b b.wr_q) (16*k+j))
        (Photon.Science.pairCount k j b.pairs_q b.lags_q logs.2) := by
  have ok := rtl_histories traffic
  exact ⟨ok.countsA.bins k j lag pair, ok.countsB.bins k j lag pair⟩

end Duplex.SampleHistory
