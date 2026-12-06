import Vulnology.CWE.PrivilegeDropExamples
import Vulnology.Mod.ExceptionalCheck

/-! The exceptional condition is failure of the same privilege drop. A success
decision must be complemented before it can be interpreted as a failure signal.
The unusual-condition classification is an explicit premise. -/
namespace CWE

def PrivilegeDropCheck.exceptionalChecks
    (m : PrivilegeDropCheck Attempt Capability) (unusual : Attempt → Prop) :
    ExceptionalConditionCheck Attempt Unit where
  inScope := m.inScope
  reached := m.attempted
  unusual := fun attempt _ => unusual attempt
  required := fun _ _ => True
  holds := fun attempt _ => ¬ m.Succeeded attempt
  check := fun attempt _ => (m.check attempt).map Bool.not

theorem privilegeDropCheck_failure_iff_exceptionalCheck_failure
    {m : PrivilegeDropCheck Attempt Capability} {unusual : Attempt → Prop} {attempt}
    (rare : unusual attempt) :
    ImproperPrivilegeDropCheck m attempt ↔
      ImproperExceptionalConditionCheck (m.exceptionalChecks unusual) attempt := by
  constructor
  · rintro ⟨scope, attempted, wrong⟩
    refine ⟨scope, attempted, (), rare, trivial, ?_⟩
    intro correct
    exact wrong ((Decision.correct_complement_iff _ _).mp correct)
  · rintro ⟨scope, attempted, _, _, _, wrong⟩
    refine ⟨scope, attempted, ?_⟩
    intro correct
    exact wrong ((Decision.correct_complement_iff _ _).mpr correct)

end CWE
