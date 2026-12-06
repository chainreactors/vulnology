import Vulnology.CWE.ServerRetrieval

namespace VulnologyTests.Proofs.ServerRetrieval

theorem case_918_contained : (
open CWE CWE.ServerRetrieval in ∀ {O S N D C : Type} {m : Model O S N D C} {o}, (∀ n d, m.fetched o n d → m.expected o d) → (∀ s d, m.admitted o s d → m.expected o d) → ¬ ServerSideRequestForgery m o
) :=
CWE.ServerRetrieval.confined

theorem case_918_client : (
open CWE CWE.ServerRetrieval in ∀ {O S N D C : Type} {m : Model O S N D C} {o}, ¬ m.server o → ¬ ServerSideRequestForgery m o
) :=
CWE.ServerRetrieval.client

end VulnologyTests.Proofs.ServerRetrieval
