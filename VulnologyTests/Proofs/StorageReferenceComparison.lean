import Vulnology.CWE.StorageReferenceComparison

namespace VulnologyTests.Proofs.StorageReferenceComparison

theorem case_1097_applied_reference_instead : (
open CWE in ∀ {E O I Occ Op Res : Type} {m : AssociatedOperations E O I} {used storable} (c : ObjectComparison Occ E Op Res) (q : Occ), MissingStorableComparison m used storable (c.operation.comparison.left q) → c.contentsRequired q → c.equivalentContents q (c.operation.comparison.left q) (c.operation.comparison.right q) → (∀ o, m.selected (c.operation.comparison.left q) o → ¬ m.available (c.operation.comparison.left q) o → ∃ op result, c.operation.Applied q op result ∧ c.referenceOperator q op ∧ ¬ c.detectsEquivalent q result) → ComparisonOfReferencesInsteadOfContents c q
) :=
@CWE.missing_comparison_with_reference_use

theorem case_1097_without_applied_comparison : (
open CWE in ∃ (m : AssociatedOperations Unit Unit Unit) (c : ObjectComparison Unit Unit Unit Bool), MissingStorableComparison m (fun _ => True) (fun _ => True) (c.operation.comparison.left ()) ∧ ¬ ComparisonOfReferencesInsteadOfContents c ()
) :=
CWE.missing_comparison_without_application

end VulnologyTests.Proofs.StorageReferenceComparison
