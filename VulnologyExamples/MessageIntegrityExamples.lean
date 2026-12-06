import Vulnology.CWE.MessageIntegrityException

namespace CWE.IntegrityExamples

/-- One message/value pair at one required receiver site. The independent
property is fixed before choosing the observed decision. -/
abbrev receiver (valid : Prop) (observed : Option Bool) : InputValidation (Unit × Unit × Unit) where
  site := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => observed⟩
  property := fun _ => valid

theorem receiver_iff (valid : Prop) (observed : Option Bool) :
    ImproperIntegrityCheckValueValidation (receiver valid observed) () ↔
      ¬ Decision.Correct valid observed := by
  constructor
  · rintro ⟨_, _, _, wrong⟩
    exact wrong
  · intro wrong
    exact ⟨(), (), ⟨trivial, trivial, trivial⟩, wrong⟩

theorem comparison_errors :
    ImproperIntegrityCheckValueValidation (receiver False (some true)) () ∧
    ImproperIntegrityCheckValueValidation (receiver True (some false)) () ∧
    ¬ ImproperIntegrityCheckValueValidation (receiver False (some false)) () := by
  simp [receiver_iff, Decision.Correct, Decision.Agrees]

abbrev exceptionCheck (unusual : Prop) : ExceptionalConditionCheck Unit Unit where
  inScope := fun _ => True
  reached := fun _ => True
  unusual := fun _ _ => unusual
  holds := fun _ _ => True
  required := fun _ _ => True
  check := fun _ _ => none

theorem missing_check_transfers :
    ImproperExceptionalConditionCheck (exceptionCheck True) () :=
  integrityValue_failure_with_exception_binding
    ((receiver_iff False none).mpr (Decision.absent_not_correct _))
    (fun _ _ _ => ⟨trivial, trivial, (), trivial, trivial, by simp, rfl⟩)

theorem missing_check_without_unusual_condition :
    ImproperIntegrityCheckValueValidation (receiver False none) () ∧
    ¬ ImproperExceptionalConditionCheck (exceptionCheck False) () := by
  refine ⟨(receiver_iff False none).mpr (Decision.absent_not_correct _), ?_⟩
  rintro ⟨_, _, _, unusual, _⟩
  exact unusual

end CWE.IntegrityExamples
