import Vulnology.CWE.Decision
import Vulnology.CWE.CWE252UncheckedReturnValue

/-! CWE-253, Base. A performed return-value check fails to detect an actual
error/exceptional return. A successful return does not disprove a defective
check on another execution; the program-level claim quantifies over calls.
Merely flagging a successful value is not evidence of a missed error. -/
namespace CWE

abbrev IncorrectReturnValueCheck (m : ReturnValueCheck Call Value) (call : Call) : Prop :=
  m.inScope call ∧ ∃ value, m.returned call = some value ∧
    m.requiresCheck call value ∧ m.exceptional call value ∧ m.check call value = some false

theorem uncheckedReturn_excludes_incorrectReturnCheck
    {m : ReturnValueCheck Call Value} {call}
    (unchecked : UncheckedReturnValue m call) : ¬ IncorrectReturnValueCheck m call := by
  rcases unchecked with ⟨_, value, returned, _, absent⟩
  rintro ⟨_, other, same, _, _, performed⟩
  have equal := Option.some.inj (returned.symm.trans same)
  subst other
  rw [absent] at performed
  cases performed

theorem correctReturnChecks_exclude_defects
    {m : ReturnValueCheck Call Value} {call}
    (correct : ∀ value, m.returned call = some value → m.requiresCheck call value →
      Decision.Correct (m.exceptional call value) (m.check call value)) :
    ¬ UncheckedReturnValue m call ∧ ¬ IncorrectReturnValueCheck m call := by
  constructor
  · rintro ⟨_, value, returned, required, absent⟩
    have checked := correct value returned required
    rw [absent] at checked
    exact Decision.absent_not_correct _ checked
  · rintro ⟨_, value, returned, required, exceptional, performed⟩
    exact Decision.rejected_implies_not_property (correct value returned required) performed exceptional

end CWE
