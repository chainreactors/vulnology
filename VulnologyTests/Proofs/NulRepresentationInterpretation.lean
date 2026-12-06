import Vulnology.CWE.NulRepresentationInterpretation

namespace VulnologyTests.Proofs.NulRepresentationInterpretation

theorem case_626_to_436 : (
open CWE CWE.NulRepresentation in ∀ {a : Assessment}, NullByteInteractionError a.model () → a.sender.1 ≠ a.receiver.1 → ∀ {sent : Bool}, sent = true → ∀ conforms, InterpretationConflict (a.peerModel sent conforms) ()
) :=
CWE.NulRepresentation.to_436

theorem case_626_no_peer_action : (
open CWE CWE.NulRepresentation in ∀ conforms, NullByteInteractionError changed.model () ∧ ¬ InterpretationConflict (changed.peerModel false conforms) ()
) :=
CWE.NulRepresentation.no_peer_action

end VulnologyTests.Proofs.NulRepresentationInterpretation
