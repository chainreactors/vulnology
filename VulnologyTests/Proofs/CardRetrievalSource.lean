import Vulnology.CWE.CardRetrievalSource

namespace VulnologyTests.Proofs.CardRetrievalSource

theorem case_918_decision : (
open CWE CWE.ServerRetrieval in ∀ e : Source.Evidence, e.finding = true ↔ ServerSideRequestForgery e.model ()
) :=
CWE.ServerRetrieval.Source.Evidence.decision

end VulnologyTests.Proofs.CardRetrievalSource
