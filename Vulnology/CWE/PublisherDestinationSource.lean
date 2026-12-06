import Vulnology.CWE.CommunicationOrigin
import Vulnology.CWE.ChannelPeersSource

namespace CWE.ChannelPeers

/-- Sending to an unintended endpoint of an existing channel leaves open how a
channel was created for an outgoing request and which destination it specified.
Both completions preserve the publisher's reached and intended peer sets. -/
def CreationUndetermined (e : Evidence) : Prop :=
  ∃ m : Bool → OutgoingChannel Unit Unit Unit Bool,
    (∀ opened peer, e.model.intended () () peer ↔ (m opened).correct () () peer) ∧
    (∀ opened, e.model.admits () () ((m opened).specified () () ())) ∧
    ¬ IncorrectlySpecifiedDestinationInCommunicationChannel (m false) () () () ∧
    IncorrectlySpecifiedDestinationInCommunicationChannel (m true) () () ()

theorem sender_creation_boundary (e : Evidence) (h : e.violation) : CreationUndetermined e := by
  obtain ⟨_, _, _, p, reached, wrong⟩ := h
  let m := fun (opened : Bool) => (⟨fun _ _ _ => opened = true, fun _ _ _ => p,
    fun _ _ b => e.intended b = true⟩ : OutgoingChannel Unit Unit Unit Bool)
  exact ⟨m, fun _ _ => Iff.rfl, fun _ => reached, fun weak => Bool.noConfusion weak.1, rfl, wrong⟩

end CWE.ChannelPeers
