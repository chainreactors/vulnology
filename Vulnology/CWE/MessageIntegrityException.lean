import Vulnology.CWE.MessageIntegrity
import Vulnology.Mod.ExceptionalCheck

namespace CWE

/-- CWE-354 transfers to CWE-754 when the same check is required to detect
invalid values as an unusual condition at a reached site. The exceptional
decision uses the opposite polarity from the integrity validation. -/
theorem integrityValue_failure_with_exception_binding {E M V Condition : Type}
    {v : InputValidation (E × M × V)} {x : ExceptionalConditionCheck E Condition} {e : E}
    (h : ImproperIntegrityCheckValueValidation v e)
    (bind : ∀ m c, v.Applies (e, m, c) → x.inScope e ∧ x.reached e ∧
      ∃ k, x.unusual e k ∧ x.required e k ∧ (x.holds e k ↔ ¬ v.property (e, m, c)) ∧
        x.check e k = (v.site.check (e, m, c)).map Bool.not) :
    ImproperExceptionalConditionCheck x e := by
  obtain ⟨m, c, applies, incorrect⟩ := h
  obtain ⟨scope, reached, k, unusual, required, holds, checked⟩ := bind m c applies
  refine ⟨scope, reached, k, unusual, required, ?_⟩
  rw [propext holds, checked, Decision.correct_complement_iff]
  exact incorrect

end CWE
