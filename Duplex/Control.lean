import Std

namespace Duplex.Ctrl

structure State where
  wr : BitVec 1
  r0 : BitVec 1
  r1 : BitVec 1
  fill : BitVec 8
  p0 : BitVec 8
  p1 : BitVec 8
  q0 : BitVec 2
  q1 : BitVec 2
  deriving Repr, DecidableEq

structure Input where
  rst : BitVec 1
  sv : BitVec 1
  t0 : BitVec 1
  t1 : BitVec 1
  retry0 : BitVec 1
  retry1 : BitVec 1
  deriving Repr, DecidableEq

structure Out where
  ready : BitVec 1
  v0 : BitVec 1
  v1 : BitVec 1
  take : BitVec 1
  publish : BitVec 1
  retire0 : BitVec 1
  retire1 : BitVec 1
  next : State
  deriving Repr, DecidableEq

def initial : State := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def active (s : State) (i : Input) : Bool :=
  i.rst == 0 && decide (s.fill ≤ 129) && decide (s.p0 ≤ 129) && decide (s.p1 ≤ 129)

def mask (id : BitVec 1) : BitVec 2 := if id = 0 then 1 else 2

def occupied (q : BitVec 2) (id : BitVec 1) : BitVec 1 :=
  if id = 0 then q.extractLsb' 0 1 else q.extractLsb' 1 1

def offered (run : Bool) (q : BitVec 2) (r retry : BitVec 1) : Bool :=
  run && occupied q r == 1 && retry == 0

def releases (offer : Bool) (t : BitVec 1) (p : BitVec 8) : Bool :=
  offer && t == 1 && p == 129

def remaining (q : BitVec 2) (r : BitVec 1) (releaseNow : Bool) :=
  if releaseNow then q &&& ~~~(mask r) else q

def progress (p : BitVec 8) (offered : Bool) (t retry : BitVec 1) (releaseNow : Bool) :=
  if retry = 1 ∨ releaseNow = true then 0 else if offered && t == 1 then p + 1 else p

/-- A subscriber releases its physical slot on its own accepted trailer. Publication
    makes the just-completed slot pending for both subscribers atomically. -/
def step (s : State) (i : Input) : Out :=
  let run := active s i
  let v0 := offered run s.q0 s.r0 i.retry0
  let v1 := offered run s.q1 s.r1 i.retry1
  let pop0 := releases v0 i.t0 s.p0
  let pop1 := releases v1 i.t1 s.p1
  let left0 := remaining s.q0 s.r0 pop0
  let left1 := remaining s.q1 s.r1 pop1
  let room := run && occupied left0 s.wr == 0 && occupied left1 s.wr == 0
  let take := room && i.sv == 1
  let pub := take && s.fill == 129
  let add := if pub then mask s.wr else 0
  let n : State :=
    ⟨if pub then ~~~s.wr else s.wr, if pop0 then ~~~s.r0 else s.r0,
     if pop1 then ~~~s.r1 else s.r1, if pub then 0 else if take then s.fill + 1 else s.fill,
     progress s.p0 v0 i.t0 i.retry0 pop0, progress s.p1 v1 i.t1 i.retry1 pop1,
     left0 ||| add, left1 ||| add⟩
  ⟨BitVec.ofBool room, BitVec.ofBool v0, BitVec.ofBool v1, BitVec.ofBool take,
   BitVec.ofBool pub, BitVec.ofBool pop0, BitVec.ofBool pop1, if run then n else initial⟩

def Out.ports (o : Out) :=
  (o.ready, o.v0, o.v1, o.take, o.publish, o.retire0, o.retire1, o.next.wr,
   o.next.r0, o.next.r1, o.next.fill, o.next.p0, o.next.p1, o.next.q0, o.next.q1)

/-- Physical ring encoding of the subscriber's logical FIFO. -/
def laneLegal (w r : BitVec 1) (p : BitVec 8) (q : BitVec 2) : Prop :=
  p ≤ 129 ∧
    (q = 0 ∧ r = w ∧ p = 0 ∨ q = mask r ∧ r ≠ w ∨ q = 3 ∧ r = w)

def legal (s : State) : Prop :=
  s.fill ≤ 129 ∧ laneLegal s.wr s.r0 s.p0 s.q0 ∧ laneLegal s.wr s.r1 s.p1 s.q1 ∧
  (s.fill ≠ 0 → occupied s.q0 s.wr = 0 ∧ occupied s.q1 s.wr = 0)

def queue (r : BitVec 1) (q : BitVec 2) : List (BitVec 1) :=
  if q = 0 then [] else if q = 3 then [r, ~~~r] else [r]

def marks (flag slot : BitVec 1) : List (BitVec 1) := if flag = 1 then [slot] else []

def rd (s : State) (lane : Bool) := if lane then s.r1 else s.r0
def pos (s : State) (lane : Bool) := if lane then s.p1 else s.p0
def pending (s : State) (lane : Bool) := if lane then s.q1 else s.q0
def valid (o : Out) (lane : Bool) := if lane then o.v1 else o.v0
def retire (o : Out) (lane : Bool) := if lane then o.retire1 else o.retire0
def readyIn (i : Input) (lane : Bool) := if lane then i.t1 else i.t0
def retryIn (i : Input) (lane : Bool) := if lane then i.retry1 else i.retry0
def waiting (s : State) (lane : Bool) := queue (rd s lane) (pending s lane)

def after (s : State) (traffic : List Input) := traffic.foldl (fun s i => (step s i).next) s

/-- Logical histories of retirements, remaining work, and publications. -/
def eventLog (s : State) (lane : Bool) : List Input →
    List (BitVec 1) × List (BitVec 1) × List (BitVec 1)
  | [] => ([], waiting s lane, [])
  | i :: rest =>
    let o := step s i
    let tail := eventLog o.next lane rest
    (marks (retire o lane) (rd s lane) ++ tail.1, tail.2.1,
      marks o.publish s.wr ++ tail.2.2)

end Duplex.Ctrl
