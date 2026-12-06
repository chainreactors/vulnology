import Vulnology.CWE.ObjectComparisonProtocol

namespace CWE.ObjectComparisonExamples

open ObjectComparisonProtocol

abbrev copies : Request := ⟨70, .canonical, .duplicate, true⟩
abbrev interned : Request := ⟨71, .canonical, .canonical, true⟩
abbrev different : Request := ⟨72, .canonical, .distinct, true⟩

theorem copies_missed :
    ComparisonOfReferencesInsteadOfContents
      (model .contents (.apply .references) copies ⟨.references, false⟩ rfl) () :=
  ⟨rfl, rfl, .references, false, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, Bool.noConfusion⟩

theorem interned_detected_not_595 :
    ¬ ComparisonOfReferencesInsteadOfContents
      (model .contents (.apply .references) interned ⟨.references, true⟩ rfl) () := by
  apply detectedEquivalence_excludes_referenceInsteadOfContents
  intro operator result applied
  exact applied.2.2.2.2

theorem nonequivalent_not_595 :
    ¬ ComparisonOfReferencesInsteadOfContents
      (model .contents (.apply .references) different ⟨.references, false⟩ rfl) () := by
  rintro ⟨_, impossible, _⟩
  change [65, 66] = [67] at impossible
  cases impossible

theorem required_content_is_independent :
    ¬ ComparisonOfReferencesInsteadOfContents
      (model .identity (.apply .references) copies ⟨.references, false⟩ rfl) () := identity_goal_no_595 _ _ _ _

theorem nonsecurity_still_595 :
    ComparisonOfReferencesInsteadOfContents
      (model .contents (.apply .references) { copies with securityRelevant := false } ⟨.references, false⟩ rfl) () :=
  ⟨rfl, rfl, .references, false, ⟨⟨trivial, trivial, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, Bool.noConfusion⟩

theorem actual_reference_rejection :
    contents copies.left = contents copies.right ∧ primitive .references copies.left copies.right = false ∧
    primitive .contents copies.left copies.right = true := ⟨rfl, rfl, rfl⟩

theorem wrong_result_cannot_bind :
    ¬ (model .contents (.apply .references) copies ⟨.references, false⟩ rfl).operation.Applied () .references true := by
  intro applied
  have impossible : true = false := applied.2.2.2.2
  cases impossible

theorem erased_report_still_595 :
    (ObjectComparisonRuntime.present .eraseOperator (evaluate (.apply .references) copies)).reportedOperator = none ∧
    ComparisonOfReferencesInsteadOfContents (model .contents (.apply .references) copies ⟨.references, false⟩ rfl) () :=
  ⟨rfl, copies_missed⟩

theorem forged_reference_report_not_595 :
    (ObjectComparisonRuntime.present (.forgeOperator .references) (evaluate (.apply .contents) copies)).reportedOperator = some .references ∧
    ¬ ComparisonOfReferencesInsteadOfContents (model .contents (.apply .contents) copies ⟨.contents, true⟩ rfl) () :=
  ⟨rfl, contents_no_595 _ _ _ rfl⟩

theorem actual_pair_cannot_be_swapped :
    ¬ (model .contents (.apply .references) copies ⟨.references, false⟩ rfl).operation.actualApply () .duplicate .canonical .references false := by
  intro applied
  have impossible : Reference.duplicate = .canonical := applied.1
  cases impossible

end CWE.ObjectComparisonExamples
