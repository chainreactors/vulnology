import Vulnology.CWE.UrlPolicyNamespace

namespace VulnologyTests.Proofs.UrlPolicyNamespace

theorem case_647_canonical_key : (
open CWE CWE.URLNamespace in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r : R}, m.interpretation r = .resolved → ¬ NoncanonicalURLPathsForAuthorization m n r
) :=
@CWE.URLNamespace.resolved

theorem case_647_canonical_only_admission : (
open CWE CWE.URLNamespace in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r : R}, n.requiresCanonicalAtAdmission r → ¬ NoncanonicalURLPathsForAuthorization m n r
) :=
@CWE.URLNamespace.admitted

theorem case_647_same_ordered_resolution : (
open CWE CWE.URLNamespace in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r : R}, NoncanonicalURLPathsForAuthorization m n r → m.sequence.requiresTransformFirst r → m.canonical.transformation.Applied r → m.sequence.CheckBeforeTransform r → ValidateBeforeCanonicalize m.canonical m.sequence r
) :=
@CWE.URLNamespace.to_180

theorem case_647_same_decision_entitlement : (
open CWE CWE.URLNamespace in ∀ {R U T : Type} {m : URLAuthorizationOrder R U T} {n : Lookup R U} {r : R}, NoncanonicalURLPathsForAuthorization m n r → (∀ d, n.decisionAt r (m.canonical.transformation.input r) = some d → ¬ m.authorization.DecisionCorrect r d) → IncorrectAuthorization m.authorization r
) :=
@CWE.URLNamespace.to_863

end VulnologyTests.Proofs.UrlPolicyNamespace
