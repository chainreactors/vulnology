import VulnologyExamples.ReturnValueExamples
import Vulnology.Mod.ExceptionalCheck
import Vulnology.CWE.ReturnExceptionalCheck

namespace CWE.ReturnExceptionalExamples

open ReturnExamples

theorem unchecked_promotes_with_condition_binding :
    ∃ value, ImproperExceptionalConditionCheck
      ((fromCheck unchecked).exceptionalChecks (fun _ _ => True)) (some 0, value) :=
  uncheckedReturn_implies_exceptionalCheckFailure unchecked_success (fun _ _ => trivial)

theorem missed_error_promotes_with_condition_binding :
    ∃ value, ImproperExceptionalConditionCheck
      ((fromCheck wrong).exceptionalChecks (fun _ _ => True)) (some (-1), value) :=
  incorrectReturnCheck_implies_exceptionalCheckFailure comparison_misses_failure (fun _ _ => trivial)

theorem repaired_excludes_exceptional_check_failure (site) :
    ¬ ImproperExceptionalConditionCheck
      ((fromCheck repaired).exceptionalChecks (fun _ _ => True)) site :=
  correctChecks_exclude_exceptionalCheckFailure (fun _ _ _ => repaired_checks site.1 site.2)

theorem taxonomy_does_not_supply_unusual_condition (site) :
    ¬ ImproperExceptionalConditionCheck
      ((fromCheck unchecked).exceptionalChecks (fun _ _ => False)) site := by
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

/-- A reached asynchronous condition, with no function-return mechanism. -/
abbrev asynchronous (check : Option Bool) : ExceptionalConditionCheck Bool Unit where
  inScope := fun _ => True
  reached := fun _ => True
  unusual := fun _ _ => True
  required := fun _ _ => True
  holds := fun site _ => site = true
  check := fun _ _ => check

theorem asynchronous_missing : ImproperExceptionalConditionCheck (asynchronous none) true :=
  ⟨trivial, trivial, (), trivial, trivial, Decision.absent_not_correct _⟩

theorem asynchronous_incorrect : ImproperExceptionalConditionCheck (asynchronous (some false)) true := by
  refine ⟨trivial, trivial, (), trivial, trivial, ?_⟩
  intro correct
  exact Decision.rejected_implies_not_property correct rfl rfl

theorem false_alarm_is_incorrect_condition_check :
    ImproperExceptionalConditionCheck (asynchronous (some true)) false := by
  refine ⟨trivial, trivial, (), trivial, trivial, ?_⟩
  intro correct
  have impossible := Decision.accepted_implies_property correct rfl
  cases impossible

theorem unreached_site_has_no_observed_defect :
    ¬ ImproperExceptionalConditionCheck
      { asynchronous none with reached := fun _ => False } true :=
  fun h => h.2.1

end CWE.ReturnExceptionalExamples
