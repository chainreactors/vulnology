import Vulnology.CWE.CWE695LowLevelFunctionality

namespace CWE.LowLevelFunctionalityExamples

def standard : CallerSpecification.Standard := ⟨.framework, "managed-runtime", "1"⟩
def usage : ProhibitedCode.Use Nat Nat Nat := ⟨7, 11, 1⟩
def model : CodeUseSpecification.Model Nat Nat Nat where
  policy := ⟨7, [(1, .prohibited), (2, .permitted)]⟩
  uses := [usage]
  standard := standard
  required _ := True

def lowLevel (use : ProhibitedCode.Use Nat Nat Nat) : Prop := use.target = 1

theorem explicit_required_low_level_use : UseOfLowLevelFunctionality model lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem same_use_proves_parent : ImproperFollowingOfSpecificationByCaller model.caller 7 :=
  lowLevelFunctionality_implies_callerViolation explicit_required_low_level_use

theorem same_use_proves_prohibited_code : UseOfProhibitedCode model.policy model.uses :=
  CodeUseSpecification.violation_has_prohibited_use
    (lowLevelFunctionality_implies_requiredCodeViolation explicit_required_low_level_use)

theorem declaration_without_use_is_insufficient :
    ¬ UseOfLowLevelFunctionality { model with uses := [] } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem another_context_cannot_supply_prohibition :
    ¬ UseOfLowLevelFunctionality { model with uses := [⟨8, 11, 1⟩] } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem another_identity_cannot_supply_prohibition :
    ¬ UseOfLowLevelFunctionality { model with uses := [⟨7, 11, 3⟩] } (fun _ => True) := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem permitted_low_level_use_is_not_695 :
    ¬ UseOfLowLevelFunctionality { model with policy := ⟨7, [(1, .permitted)]⟩ } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem optional_standard_is_not_required :
    UseOfProhibitedCode model.policy model.uses ∧
      ¬ UseOfLowLevelFunctionality { model with required := fun _ => False } lowLevel := by
  constructor
  · exact same_use_proves_prohibited_code
  · simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem prohibited_high_level_use_still_violates_parent :
    ImproperFollowingOfSpecificationByCaller model.caller 7 ∧
      ¬ UseOfLowLevelFunctionality model (fun _ => False) := by
  constructor
  · exact same_use_proves_parent
  · simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem ambiguous_rule_is_not_explicit_prohibition :
    ¬ UseOfLowLevelFunctionality
      { model with policy := ⟨7, [(1, .prohibited), (1, .permitted)]⟩ } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem unknown_other_use_does_not_erase_witness :
    UseOfLowLevelFunctionality { model with uses := [⟨7, 12, 3⟩, usage] } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

theorem requirement_for_another_site_is_insufficient :
    ¬ UseOfLowLevelFunctionality { model with required := fun use => use.site = 12 } lowLevel := by
  simp [UseOfLowLevelFunctionality, model, lowLevel, usage, ProhibitedCode.Policy.decision,
    CheckedInput.lookupUnique, bind, Except.bind, pure, Except.pure]

end CWE.LowLevelFunctionalityExamples
