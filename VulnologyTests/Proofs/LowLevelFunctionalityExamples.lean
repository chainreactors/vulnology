import VulnologyExamples.LowLevelFunctionalityExamples

namespace VulnologyTests.Proofs.LowLevelFunctionalityExamples

theorem case_695_explicit_required_low_level_use : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality model lowLevel
) :=
CWE.LowLevelFunctionalityExamples.explicit_required_low_level_use

theorem case_695_same_use_proves_parent : (
open CWE CWE.LowLevelFunctionalityExamples in ImproperFollowingOfSpecificationByCaller model.caller 7
) :=
CWE.LowLevelFunctionalityExamples.same_use_proves_parent

theorem case_695_same_use_proves_prohibited_code : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfProhibitedCode model.policy model.uses
) :=
CWE.LowLevelFunctionalityExamples.same_use_proves_prohibited_code

theorem case_695_declaration_without_use_is_insufficient : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality { model with uses := [] } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.declaration_without_use_is_insufficient

theorem case_695_another_context_cannot_supply_prohibition : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality { model with uses := [⟨8, 11, 1⟩] } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.another_context_cannot_supply_prohibition

theorem case_695_another_identity_cannot_supply_prohibition : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality { model with uses := [⟨7, 11, 3⟩] } (fun _ => True)
) :=
CWE.LowLevelFunctionalityExamples.another_identity_cannot_supply_prohibition

theorem case_695_permitted_low_level_use_is_not_695 : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality { model with policy := ⟨7, [(1, .permitted)]⟩ } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.permitted_low_level_use_is_not_695

theorem case_695_optional_standard_is_not_required : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfProhibitedCode model.policy model.uses ∧
      ¬ UseOfLowLevelFunctionality { model with required := fun _ => False } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.optional_standard_is_not_required

theorem case_695_prohibited_high_level_use_still_violates_parent : (
open CWE CWE.LowLevelFunctionalityExamples in ImproperFollowingOfSpecificationByCaller model.caller 7 ∧
      ¬ UseOfLowLevelFunctionality model (fun _ => False)
) :=
CWE.LowLevelFunctionalityExamples.prohibited_high_level_use_still_violates_parent

theorem case_695_ambiguous_rule_is_not_explicit_prohibition : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality
      { model with policy := ⟨7, [(1, .prohibited), (1, .permitted)]⟩ } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.ambiguous_rule_is_not_explicit_prohibition

theorem case_695_unknown_other_use_does_not_erase_witness : (
open CWE CWE.LowLevelFunctionalityExamples in UseOfLowLevelFunctionality { model with uses := [⟨7, 12, 3⟩, usage] } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.unknown_other_use_does_not_erase_witness

theorem case_695_requirement_for_another_site_is_insufficient : (
open CWE CWE.LowLevelFunctionalityExamples in ¬ UseOfLowLevelFunctionality { model with required := fun use => use.site = 12 } lowLevel
) :=
CWE.LowLevelFunctionalityExamples.requirement_for_another_site_is_insufficient

end VulnologyTests.Proofs.LowLevelFunctionalityExamples
