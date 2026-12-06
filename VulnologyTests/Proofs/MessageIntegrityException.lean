import Vulnology.CWE.MessageIntegrityException

namespace VulnologyTests.Proofs.MessageIntegrityException

theorem case_354_exception_binding : (
open CWE in ∀ {E M V Condition : Type} {v : InputValidation (E × M × V)} {x : ExceptionalConditionCheck E Condition} {e : E}, ImproperIntegrityCheckValueValidation v e → (∀ m c, v.Applies (e, m, c) → x.inScope e ∧ x.reached e ∧ ∃ k, x.unusual e k ∧ x.required e k ∧ (x.holds e k ↔ ¬ v.property (e, m, c)) ∧ x.check e k = (v.site.check (e, m, c)).map Bool.not) → ImproperExceptionalConditionCheck x e
) :=
CWE.integrityValue_failure_with_exception_binding

end VulnologyTests.Proofs.MessageIntegrityException
