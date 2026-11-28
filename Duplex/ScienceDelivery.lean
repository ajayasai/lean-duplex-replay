import Duplex.Published

namespace Duplex.ScienceDelivery

/-- Encode the two original frozen scientific images as one immutable multicast packet. -/
def encode (a b : Photon.FrameValue) : Store.Image :=
  Store.pack 130 fun k => Photon.Readout.expected a.1 a.2 k ++ Photon.Readout.expected b.1 b.2 k

def upstream (s : State) := List.zipWith encode (Photon.queuedFrames s.a) (Photon.queuedFrames s.b)

def sealed (s : State) (i : Inputs) :=
  List.zipWith encode (Photon.closedFrames s.a (inputA s i)) (Photon.closedFrames s.b (inputB s i))

/-- A subscriber's outstanding packets include sealed images still being sent to replay storage. -/
def outstanding (s : State) (lane : Bool) := queued s lane ++ upstream s

private theorem source_edge {s : State} {pa pb : List (BitVec 4)} (ok : Phase.Invariant s pa pb)
    (p : Packet.Partial s) (i : Inputs) (run : i.rst = 0) :
    published s i ++ upstream (step s i).1 = upstream s ++ sealed s i := by
  let a := inputA s i
  let b := inputB s i
  have same := Acq.joint_controls ok.locked (Phase.shared s i)
  change Photon.ringCtl s.a a = Photon.ringCtl s.b b at same
  have al := Photon.frame_value_edge s.a a ok.countsA.ring run
  have bl := Photon.frame_value_edge s.b b ok.countsB.ring run
  have waitLen : (Photon.queuedFrames s.a).length = (Photon.queuedFrames s.b).length := by
    have rd : s.a.rd_q = s.b.rd_q := congrArg Photon.Ring.State.rd ok.locked.ring
    have count : s.a.count_q = s.b.count_q := congrArg Photon.Ring.State.count ok.locked.ring
    simp only [Photon.queuedFrames, List.length_map, rd, count]
  have leaveLen : (Photon.retiredFrames s.a a).length = (Photon.retiredFrames s.b b).length := by
    simp only [Photon.retiredFrames, List.length_map, ok.locked.ring, same]
  have law := congr (congrArg (List.zipWith encode) al) bl
  rw [List.zipWith_append leaveLen, List.zipWith_append waitLen] at law
  change List.zipWith encode (Photon.retiredFrames s.a a) (Photon.retiredFrames s.b b) ++
    upstream (step s i).1 = upstream s ++ sealed s i at law
  rw [← law]
  apply congrArg (fun xs => xs ++ upstream (step s i).1)
  have popA := (Phase.motion i ok).2.1.symm
  change Photon.Ring.didPop (Photon.ringCtl s.a a) = (outcome s i).publish at popA
  have popB := same ▸ popA
  by_cases pub : (outcome s i).publish = 1
  · simp only [published, Ctrl.marks, ite_true, List.map_cons, List.map_nil,
      Photon.retiredFrames, Photon.Ring.drained, popA, popB, pub, List.zipWith]
    rw [Packet.published_image ok p i pub]
    rfl
  · simp only [published, Ctrl.marks, ite_eq_right pub, List.map_nil, Photon.retiredFrames,
      Photon.Ring.drained, popA, popB, List.zipWith]

private theorem value_edge {s : State} {pa pb : List (BitVec 4)} (ok : Phase.Invariant s pa pb)
    (p : Packet.Partial s) (i : Inputs) (lane : Bool) (run : i.rst = 0) :
    retired s i lane ++ outstanding (step s i).1 lane = outstanding s lane ++ sealed s i := by
  unfold outstanding
  rw [← List.append_assoc, Duplex.value_edge _ _ _ ok.ctrl run, List.append_assoc, source_edge ok p i run,
    List.append_assoc]

/-- The first history is completed subscriber packets. The second is paired acquisitions at seal. -/
def record (s : State) (lane : Bool) : List Inputs → List Store.Image × List Store.Image
  | [] => ([],[])
  | i :: rest =>
    let tail := record (step s i).1 lane rest
    (retired s i lane ++ tail.1, sealed s i ++ tail.2)

private theorem interval (s : State) (traffic : List Inputs) (pa pb : List (BitVec 4))
    (lane : Bool) (ok : Phase.Invariant s pa pb) (p : Packet.Partial s)
    (live : ∀ i ∈ traffic, i.rst = 0) :
    (record s lane traffic).1 ++ outstanding (after s traffic) lane =
      outstanding s lane ++ (record s lane traffic).2 := by
  induction traffic generalizing s pa pb with
  | nil => simp [record, after]
  | cons i rest ih =>
    have more := ih _ _ _ (Phase.advance s i pa pb ok) (Packet.partial_next i ok p)
      (fun j hj => live j (List.mem_cons_of_mem _ hj))
    have head := value_edge ok p i lane (live i (by simp))
    simp only [record, after]
    rw [List.append_assoc, more, ← List.append_assoc, head, List.append_assoc]

/-- End-to-end content and order from scientific cuts to subscriber retirement. For either
    subscriber, completed packets followed by all outstanding packets equal its initial backlog
    followed by newly sealed packets. Retries can occur on arbitrary edges. -/
theorem sealed_to_subscriber (prefix_ traffic : List Inputs) (lane : Bool)
    (live : ∀ i ∈ traffic, i.rst = 0) :
    let s := after initial prefix_
    (record s lane traffic).1 ++ outstanding (after s traffic) lane =
      outstanding s lane ++ (record s lane traffic).2 := by
  obtain ⟨a,b,ok,p⟩ := Packet.reachable prefix_
  exact interval _ traffic a b lane ok p live

end Duplex.ScienceDelivery
