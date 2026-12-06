import Vulnology.CWE.ClassComparisonProtocol

namespace CWE.ClassComparisonExamples

open ClassComparisonProtocol

abbrev collision : Request := ⟨60, .primary, .plugin, true⟩
abbrev same : Request := ⟨61, .primary, .primary, true⟩
abbrev distinct : Request := ⟨62, .primary, .unrelated, true⟩

theorem same_name_different_loader :
    className collision.left = className collision.right ∧ loader collision.left ≠ loader collision.right ∧
    primitive .classNames collision.left collision.right = true ∧ collision.left ≠ collision.right := by decide

theorem coincidentally_correct_still_486 :
    ComparisonOfClassesByName (model (.apply .classNames) same ⟨.classNames, true⟩ rfl) () ∧
    primitive .classNames same.left same.right = primitive .identity same.left same.right :=
  ⟨names_are_486 same, rfl⟩

theorem correct_rejection_still_486 :
    ComparisonOfClassesByName (model (.apply .classNames) distinct ⟨.classNames, false⟩ rfl) () ∧
    primitive .classNames distinct.left distinct.right = primitive .identity distinct.left distinct.right :=
  ⟨names_are_486 distinct, rfl⟩

theorem nonsecurity_still_486 :
    ComparisonOfClassesByName
      (model (.apply .classNames) { same with securityRelevant := false } ⟨.classNames, true⟩ rfl) () := names_are_486 _

theorem nonclass_names_not_486 :
    ¬ ComparisonOfClassesByName
      { model (.apply .classNames) same ⟨.classNames, true⟩ rfl with areClasses := fun _ _ _ => False } () := by
  rintro ⟨impossible, _⟩
  exact impossible

theorem actual_operator_cannot_be_forged :
    ¬ (model (.apply .identity) collision ⟨.identity, false⟩ rfl).operation.Applied () .classNames false := by
  intro applied
  have impossible : Operator.classNames = .identity := applied.2.2.2.1
  cases impossible

theorem erased_report_still_486 :
    (ObjectComparisonRuntime.present .eraseOperator (evaluate (.apply .classNames) collision)).reportedOperator = none ∧
    ComparisonOfClassesByName (model (.apply .classNames) collision ⟨.classNames, true⟩ rfl) () :=
  ⟨rfl, names_are_486 collision⟩

theorem forged_name_report_not_486 :
    (ObjectComparisonRuntime.present (.forgeOperator .classNames) (evaluate (.apply .identity) collision)).reportedOperator = some .classNames ∧
    ¬ ComparisonOfClassesByName (model (.apply .identity) collision ⟨.identity, false⟩ rfl) () :=
  ⟨rfl, identity_no_486 _ _ rfl⟩

theorem actual_pair_cannot_be_swapped :
    ¬ (model (.apply .identity) collision ⟨.identity, false⟩ rfl).operation.actualApply () .plugin .primary .identity false := by
  intro applied
  have impossible : ClassToken.plugin = .primary := applied.1
  cases impossible

end CWE.ClassComparisonExamples
