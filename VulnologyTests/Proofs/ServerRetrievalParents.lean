import Vulnology.CWE.ServerRetrievalParents

namespace VulnologyTests.Proofs.ServerRetrievalParents

theorem case_918_unensured : (
open CWE CWE.ServerRetrieval in ServerSideRequestForgery broadAdmission ()
) :=
CWE.ServerRetrieval.expected_fetch_unensured

theorem case_918_to_610 : (
open CWE CWE.ServerRetrieval in ∀ {O S N D C : Type} {m : Model O S N D C} {o} (controls : O → N → Prop), ServerSideRequestForgery m o → (∀ s n d, m.received o s n → m.fetched o n d → ¬ m.ensures o s d → controls o n ∧ ¬ m.expected o d) → ExternallyControlledReferenceToAnotherSphere (m.controlledReference controls) o
) :=
CWE.ServerRetrieval.to_610

theorem case_918_to_441 : (
open CWE CWE.ServerRetrieval in ∀ {O S N D C : Type} {m : Model O S N D C} {o} (outside : O → D → Prop) (preserves : O → S → N → D → Prop), ServerSideRequestForgery m o → (∀ s n d, m.received o s n → m.fetched o n d → ¬ m.ensures o s d → outside o d ∧ ¬ preserves o s n d) → UnintendedProxyOrIntermediary (m.intermediary outside preserves) o
) :=
CWE.ServerRetrieval.to_441

theorem case_918_actual_inside : (
open CWE CWE.ServerRetrieval in ¬ ExternallyControlledReferenceToAnotherSphere (broadAdmission.controlledReference (fun _ _ => True)) ()
) :=
CWE.ServerRetrieval.no_actual_sphere_crossing

theorem case_918_origin_preserved : (
open CWE CWE.ServerRetrieval in ¬ UnintendedProxyOrIntermediary (broadAdmission.intermediary (fun _ _ => True) (fun _ _ _ _ => True)) ()
) :=
CWE.ServerRetrieval.preserved_origin

end VulnologyTests.Proofs.ServerRetrievalParents
