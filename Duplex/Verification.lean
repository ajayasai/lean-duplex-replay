import Duplex.Refinement
import Duplex.Delivery
import Duplex.Published

namespace Duplex

/-- A receiver interacting only with public pins recovers the same immutable packet
    after retry even while the other subscriber and both acquisition streams proceed. -/
theorem rtl_retry_delivery (s : State) (lane : Bool) (i : Inputs) (traffic : List Inputs)
    (ok : Ctrl.legal (controlOf s))
    (live : Ctrl.occupied (Ctrl.pending (controlOf s) lane) (Ctrl.rd (controlOf s) lane) = 1)
    (run : i.rst = 0) (retry : Delivery.destinationRetry i lane = 1)
    (ordinary : ∀ j ∈ traffic, j.rst = 0 ∧ Delivery.destinationRetry j lane = 0)
    (enough : 130 ≤ Delivery.readyEdges lane traffic) :
    (Delivery.transfers Net.duplex_replay s lane (i :: traffic)).take 130 =
      words (slot s (Ctrl.rd (controlOf s) lane)) := by
  rw [machine_refines]
  exact Delivery.retry_replays_frame s lane i traffic ok live run retry ordinary enough

/-- Every slot actually published by the RTL contains the exact two serialized source images. -/
theorem rtl_published_packet (history : List Inputs) (i : Inputs)
    (pub : (outcome (observe Net.duplex_replay initial history).1 i).publish = 1) :
    let s := (observe Net.duplex_replay initial history).1
    slot (Net.duplex_replay s i).1 s.wr = Store.pack 130 (Packet.reference s) := by
  rw [final_state] at pub ⊢
  dsimp only
  rw [edge_refines]
  obtain ⟨_, _, inv, partial_⟩ := Packet.reachable history
  exact Packet.published_image inv partial_ i pub

end Duplex
