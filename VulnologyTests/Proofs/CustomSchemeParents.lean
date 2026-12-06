import Vulnology.CWE.CustomSchemeParents

namespace VulnologyTests.Proofs.CustomSchemeParents

theorem case_939_to_862 : (
open CWE CWE.CustomScheme in ∀ {A : Type} {h : Handler A} {auth : Authorization A}, ImproperAuthorizationInHandlerForCustomURLScheme h → (∀ a, UnauthorizedAccess h.callers a → auth.Applies a) → (∀ a d, h.callers.effective a → auth.check a = some d → h.callers.intended a) → ∃ a, UnauthorizedAccess h.callers a ∧ MissingAuthorization auth a
) :=
@CWE.CustomScheme.to_missing

theorem case_939_check_present : (
open CWE CWE.CustomScheme in ImproperAuthorizationInHandlerForCustomURLScheme CWE.CustomScheme.Examples.loose ∧ ¬ MissingAuthorization CWE.CustomScheme.Examples.performed ()
) :=
⟨CWE.CustomScheme.Examples.unrestricted,CWE.CustomScheme.Examples.check_present⟩

theorem case_939_to_940 : (
open CWE CWE.CustomScheme in ∀ {A R C P : Type} {h : Handler A} {m : IncomingChannel R C A P} {r : R} {c : C}, ImproperAuthorizationInHandlerForCustomURLScheme h → (∀ a, UnauthorizedAccess h.callers a → m.establishedFor r c a) → (∀ a, UnauthorizedAccess h.callers a → m.origin.validation.Applies (r,c,a)) → (∀ a, m.origin.validSource (r,c,a) (m.origin.source (r,c,a)) → h.callers.intended a) → (∀ a, h.callers.effective a → m.origin.site.check (r,c,a) ≠ some false) → ∃ a, UnauthorizedAccess h.callers a ∧ ImproperVerificationOfSourceOfCommunicationChannel m r c a
) :=
@CWE.CustomScheme.to_origin

theorem case_939_verified_source : (
open CWE CWE.CustomScheme in ImproperAuthorizationInHandlerForCustomURLScheme CWE.CustomScheme.Examples.loose ∧ ¬ ImproperVerificationOfSourceOfCommunicationChannel CWE.CustomScheme.Examples.identified () () ()
) :=
⟨CWE.CustomScheme.Examples.unrestricted,CWE.CustomScheme.Examples.source_correct⟩

end VulnologyTests.Proofs.CustomSchemeParents
