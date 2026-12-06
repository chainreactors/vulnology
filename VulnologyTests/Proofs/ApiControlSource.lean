import Vulnology.CWE.ApiControlSource

namespace VulnologyTests.Proofs.ApiControlSource

theorem case_475_resolved_complete_value_domain : (
open CWE in ∀ {V : Type} [DecidableEq V] (e : APIControlSource.Evidence) (value : V) (domain : V → Prop), domain value → (∃ x, domain x ∧ x ≠ value) → (e.condition ↔ UndefinedBehaviorForInputToAPI (APIControl.twoClause value e.terms.control domain e.terms.atValue e.terms.otherwise))
) :=
@CWE.APIControlSource.Evidence.full_domain_iff

end VulnologyTests.Proofs.ApiControlSource
