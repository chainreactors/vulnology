import Vulnology.CWE.StorageOperations
import Vulnology.CWE.ObjectComparisonModel

namespace CWE

/-- View 1305 relates a missing comparison control to a particular comparison
only if a reference operator was actually applied in place of that control. -/
theorem missing_comparison_with_reference_use {m : AssociatedOperations E O I} {used storable}
    (c : ObjectComparison Occ E Op Res) (q : Occ)
    (bad : MissingStorableComparison m used storable (c.operation.comparison.left q))
    (required : c.contentsRequired q)
    (equivalent : c.equivalentContents q (c.operation.comparison.left q) (c.operation.comparison.right q))
    (instead : ∀ o, m.selected (c.operation.comparison.left q) o →
      ¬ m.available (c.operation.comparison.left q) o →
      ∃ op result, c.operation.Applied q op result ∧ c.referenceOperator q op ∧ ¬ c.detectsEquivalent q result) :
    ComparisonOfReferencesInsteadOfContents c q := by
  obtain ⟨_, _, o, selected, missing⟩ := bad
  exact ⟨required, equivalent, instead o selected missing⟩

theorem missing_comparison_without_application :
    ∃ (m : AssociatedOperations Unit Unit Unit) (c : ObjectComparison Unit Unit Unit Bool),
      MissingStorableComparison m (fun _ => True) (fun _ => True) (c.operation.comparison.left ()) ∧
      ¬ ComparisonOfReferencesInsteadOfContents c () := by
  let m : AssociatedOperations Unit Unit Unit := ⟨fun _ _ => True, fun _ _ _ => False⟩
  let comparison : Comparison Unit Unit Bool := {
    inScope _ := True
    reached _ := False
    left := id
    right := id
    result _ := none
    securityRelevant _ := False
    correct _ _ _ _ := True }
  let c : ObjectComparison Unit Unit Unit Bool := {
    operation := ⟨comparison, fun _ _ _ _ _ => False⟩
    contentsRequired _ := True
    equivalentContents _ _ _ := True
    referenceOperator _ _ := True
    detectsEquivalent _ b := b = true }
  exact ⟨m, c, ⟨trivial, trivial, (), trivial, fun ⟨_, absent⟩ => absent⟩,
    nonReferenceOperators_exclude_referenceInsteadOfContents (fun _ _ applied => False.elim applied.1.2.1)⟩

end CWE
