import Duplex.ControlProof

namespace Duplex.Ctrl

set_option maxHeartbeats 6000000

/-- Capture traffic and commands sent by the other subscriber cannot alter the
    selected reader's presentation, retirement, or cursor on this clock. -/
theorem reader_isolation (s : State) (a b : Input) (lane : Bool)
    (rst : a.rst = b.rst) (ready : readyIn a lane = readyIn b lane)
    (retry : retryIn a lane = retryIn b lane) :
    valid (step s a) lane = valid (step s b) lane ∧
    retire (step s a) lane = retire (step s b) lane ∧
    rd (step s a).next lane = rd (step s b).next lane ∧
    pos (step s a).next lane = pos (step s b).next lane := by
  cases lane <;> simp only [step, valid, retire, rd, pos, readyIn, retryIn, active, offered,
      progress, releases, mask, remaining, occupied, initial] at * <;> bv_checked

def retiredBy (s : State) (lane : Bool) : List Input → Bool
  | [] => false
  | i :: rest => if retire (step s i) lane = 1 then true else retiredBy (step s i).next lane rest

def credits (lane : Bool) : List Input → Nat
  | [] => 0
  | i :: rest => if readyIn i lane = 1 then credits lane rest + 1 else credits lane rest

theorem live_after (s : State) (i : Input) (lane : Bool) (ok : legal s) (run : i.rst = 0)
    (live : occupied (pending s lane) (rd s lane) = 1) (held : retire (step s i) lane ≠ 1) :
    occupied (pending (step s i).next lane) (rd (step s i).next lane) = 1 := by
  obtain ⟨_, _, reader, _, masks⟩ := reader_motion s i lane ok run
  rw [reader, masks, ite_eq_right held]
  have small : ∀ q : BitVec 2, ∀ r bit id put : BitVec 1, occupied q r = 1 → bit ≠ 1 →
      occupied (remaining q r (bit == 1) ||| (if put = 1 then mask id else 0)) r = 1 := by
    intro q r bit id put a b
    simp only [mask, remaining, occupied] at *
    bv_checked
  exact small _ _ _ _ _ live held

/-- For a pending head and an uninterrupted attempt, service completes by the
    remaining number of ready edges. The other subscriber may retry on every clock. -/
theorem finishes_within (s : State) (lane : Bool) (traffic : List Input) (ok : legal s)
    (live : occupied (pending s lane) (rd s lane) = 1)
    (running : ∀ i ∈ traffic, i.rst = 0 ∧ retryIn i lane = 0)
    (enough : 130 ≤ (pos s lane).toNat + credits lane traffic) :
    retiredBy s lane traffic = true := by
  have bound (s : State) (lane : Bool) (h : legal s) : pos s lane ≤ 129 := by
    cases lane <;> simp only [legal, laneLegal, pos] at * <;> bv_checked
  induction traffic generalizing s with
  | nil =>
    have lt : (pos s lane).toNat < 130 :=
      (by decide : ∀ p : BitVec 8, p ≤ 129 → p.toNat < 130) _ (bound s lane ok)
    simp only [credits, Nat.add_zero] at enough
    omega
  | cons i rest ih =>
    let o := step s i
    obtain ⟨reset, ordinary⟩ := running i (by simp)
    have nextRun := fun j (h : j ∈ rest) => running j (List.mem_cons_of_mem _ h)
    obtain ⟨available, trailer, _, move, _⟩ := reader_motion s i lane ok reset
    have validNow := available.mpr ⟨live, ordinary⟩
    by_cases released : retire (step s i) lane = 1
    · simp only [retiredBy, ite_eq_left released]
    · simp only [retiredBy, ite_eq_right released]
      apply ih _ (legal_next s i ok) (live_after s i lane ok reset live released) nextRun
      have noRestart : ¬(retryIn i lane = 1 ∨ retire (step s i) lane = 1) := by
        rintro (r | r)
        · rw [ordinary] at r; contradiction
        · exact released r
      rw [move, ite_eq_right noRestart]
      by_cases send : readyIn i lane = 1
      · rw [ite_eq_left ⟨validNow, send⟩]
        have nt : pos s lane ≠ 129 := fun last => released (trailer.mpr ⟨validNow,send,last⟩)
        have plus := (by decide : ∀ p : BitVec 8, p ≤ 129 → p ≠ 129 →
            (p+1).toNat = p.toNat + 1) _ (bound s lane ok) nt
        simp only [credits, ite_eq_left send] at enough
        rw [plus]
        omega
      · rw [ite_eq_right (fun h => send h.2)]
        simpa only [credits, ite_eq_right send] using enough

end Duplex.Ctrl
