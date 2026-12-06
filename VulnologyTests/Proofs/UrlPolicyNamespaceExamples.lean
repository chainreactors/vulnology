import VulnologyExamples.UrlPolicyNamespaceExamples

namespace VulnologyTests.Proofs.UrlPolicyNamespaceExamples

theorem case_647_agreed_without_resolution : (
open CWE CWE.URLNamespace in ∀ c d : Prop, let e := URLAuthorizationOrder.Examples.omitted; let m := e.model c d; NoncanonicalURLPathsForAuthorization m (Examples.publicLookup e) () ∧ ¬ IncorrectAuthorization m.authorization () ∧ ¬ ValidateBeforeCanonicalize m.canonical m.sequence ()
) :=
CWE.URLNamespace.Examples.public_label

end VulnologyTests.Proofs.UrlPolicyNamespaceExamples
