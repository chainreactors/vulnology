import Vulnology.CWE.StringComparisonProtocol

namespace CWE.StringComparisonExamples

open StringComparisonProtocol

abbrev copies : Request := ⟨80, .canonical, .duplicate, true⟩
abbrev interned : Request := ⟨81, .canonical, .canonical, true⟩

theorem wrong_operator_and_missed_contents :
    WrongOperatorInStringComparison
      (model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl) () ∧
    ComparisonOfReferencesInsteadOfContents
      (objectModel .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl) () :=
  ⟨reference_symbol_is_597 copies,
    trivial, rfl, .symbolEq, false, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, Bool.noConfusion⟩

theorem interning_does_not_approve_operator :
    WrongOperatorInStringComparison
      (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) () ∧
    ¬ ComparisonOfReferencesInsteadOfContents
      (objectModel .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) () := by
  refine ⟨reference_symbol_is_597 interned, ?_⟩
  apply detectedEquivalence_excludes_referenceInsteadOfContents
  intro operator result applied
  exact applied.2.2.2.2

theorem value_semantics_same_spelling_not_597 :
    spelling .symbolEq = "==" ∧
    ¬ WrongOperatorInStringComparison
      (model .contentSymbol (.apply .symbolEq) copies ⟨.symbolEq, true⟩ rfl) () :=
  ⟨rfl, approved_no_597 .contentSymbol .symbolEq copies _ rfl rfl⟩

theorem profile_is_not_input :
    primitive .referenceSymbol .symbolEq copies.left copies.right = false ∧
    primitive .contentSymbol .symbolEq copies.left copies.right = true := ⟨rfl, rfl⟩

theorem non_reference_wrong_operator :
    WrongOperatorInStringComparison
      (model .contentSymbol (.apply .notEqual) interned ⟨.notEqual, false⟩ rfl) () := by
  refine ⟨trivial, .notEqual, false, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
  exact Bool.noConfusion

theorem nonstrings_not_597 :
    ¬ WrongOperatorInStringComparison
      { model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl with areStrings := fun _ _ _ => False } () := by
  rintro ⟨impossible, _⟩
  exact impossible

theorem erased_report_still_597 :
    (ObjectComparisonRuntime.present .eraseOperator (evaluate .referenceSymbol (.apply .symbolEq) interned)).reportedOperator = none ∧
    WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) () :=
  ⟨rfl, reference_symbol_is_597 interned⟩

theorem forged_method_report_still_597 :
    (ObjectComparisonRuntime.present (.forgeOperator .contentMethod) (evaluate .referenceSymbol (.apply .symbolEq) interned)).reportedOperator = some .contentMethod ∧
    WrongOperatorInStringComparison (model .referenceSymbol (.apply .symbolEq) interned ⟨.symbolEq, true⟩ rfl) () :=
  ⟨rfl, reference_symbol_is_597 interned⟩

theorem constant_report_cannot_construct_execution (request : Request) :
    (ObjectComparisonRuntime.present (.forgeOperator .symbolEq) (evaluate .referenceSymbol (.constant true) request)).reportedOperator = some .symbolEq ∧
    ∀ execution, evaluate .referenceSymbol (.constant true) request ≠ .compared execution :=
  ⟨rfl, ObjectComparisonRuntime.constant_no_comparison (primitive .referenceSymbol) true request⟩

theorem actual_pair_cannot_be_swapped :
    ¬ (model .referenceSymbol (.apply .symbolEq) copies ⟨.symbolEq, false⟩ rfl).operation.actualApply () .duplicate .canonical .symbolEq false := by
  intro applied
  have impossible : ObjectComparisonProtocol.Reference.duplicate = .canonical := applied.1
  cases impossible

end CWE.StringComparisonExamples
