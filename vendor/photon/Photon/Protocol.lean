import Std

namespace Photon

abbrev RingResult :=
  BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 × BitVec 1 ×
  BitVec 2 × BitVec 2 × BitVec 2 × BitVec 8

namespace Ring

/-- Successor of a legal three-bank address. -/
def succ (b : BitVec 2) : BitVec 2 := if b = 2 then 0 else b + 1

def advance (rd n : BitVec 2) : BitVec 2 :=
  if n = 0 then rd else if n = 1 then succ rd else succ (succ rd)

def effectCount (n : BitVec 2) (push pop : Bool) : BitVec 2 :=
  n + (if push then 1 else 0) - (if pop then 1 else 0)

/-- The FIFO contains physical bank addresses in oldest-to-newest order. -/
def waiting (rd n : BitVec 2) : List (BitVec 2) :=
  if n = 0 then [] else if n = 1 then [rd] else [rd, succ rd]

structure State where
  wr : BitVec 2
  rd : BitVec 2
  count : BitVec 2
  pos : BitVec 8
  deriving Repr, DecidableEq

structure Input where
  rst : BitVec 1
  valid : BitVec 1
  cut : BitVec 1
  ready : BitVec 1
  deriving Repr, DecidableEq

def legal (s : State) : Prop :=
  s.wr ≠ 3 ∧ s.rd ≠ 3 ∧ s.count ≠ 3 ∧ s.pos ≤ 129 ∧
  s.wr = advance s.rd s.count ∧ (s.count = 0 → s.pos = 0)

def empty : State := ⟨0, 0, 0, 0⟩

def next (q : RingResult) : State :=
  ⟨q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2⟩

def didSeal (q : RingResult) := q.2.2.2.1

def didPop (q : RingResult) := q.2.2.2.2.1

end Ring

/-- Retire the trailer first, then determine whether the closing acquisition beat fits. -/
def ringStep (rst valid cut ready : BitVec 1) (wr rd count : BitVec 2)
    (pos : BitVec 8) : RingResult :=
  let running := rst == 0 && wr != 3 && rd != 3 && count != 3 && decide (pos ≤ 129)
  let available := running && count != 0
  let send := available && ready == 1
  let pop := send && pos == 129
  let room := running && (cut == 0 || count != 2 || pop)
  let take := room && valid == 1
  let closing := take && cut == 1
  (BitVec.ofBool room, BitVec.ofBool available, BitVec.ofBool take,
   BitVec.ofBool closing, BitVec.ofBool pop,
   if !running then 0 else if closing then Ring.succ wr else wr,
   if !running then 0 else if pop then Ring.succ rd else rd,
   if running then Ring.effectCount count closing pop else 0,
   if !available || pop then 0 else if send then pos + 1 else pos)

/-- The bin index in a payload starts at zero, while stream position starts at one. -/
def formatWord (pos : BitVec 8) (metadata : BitVec 28) (bin : BitVec 17)
    (crc : BitVec 16) : BitVec 32 :=
  if pos = 0 then 4#4 ++ metadata
  else if pos = 129 then 0xc000#16 ++ crc
  else if pos ≤ 128 then 0x80#8 ++ ((pos - 1).setWidth 7) ++ bin
  else 0

namespace Ring

def control (s : State) (i : Input) :=
  ringStep i.rst i.valid i.cut i.ready s.wr s.rd s.count s.pos

def after (s : State) (traffic : List Input) : State :=
  traffic.foldl (fun s i => next (control s i)) s

/-- Logical banks that leave and enter the FIFO on one edge. -/
def drained (s : State) (q : RingResult) : List (BitVec 2) :=
  if didPop q = 1 then [s.rd] else []

def sealed (s : State) (q : RingResult) : List (BitVec 2) :=
  if didSeal q = 1 then [s.wr] else []

/-- The final pending list is included so the conservation statement covers a stalled reader. -/
def bankTrace (s : State) : List Input → List (BitVec 2) × List (BitVec 2) × List (BitVec 2)
  | [] => ([], waiting s.rd s.count, [])
  | i :: rest =>
    let q := control s i
    let t := bankTrace (next q) rest
    (drained s q ++ t.1, t.2.1, sealed s q ++ t.2.2)

end Ring
end Photon
