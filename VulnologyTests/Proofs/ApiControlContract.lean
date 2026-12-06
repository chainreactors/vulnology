import Vulnology.CWE.ApiControlContract

namespace VulnologyTests.Proofs.ApiControlContract

theorem case_475_explicit_outside_guarantee : (
open CWE in ∀ {V : Type} {c : APIControl V} {v other : V}, c.designated = some v → c.admissible other → other ≠ v → c.behavior other ≠ .undefined → ¬ UndefinedBehaviorForInputToAPI c
) :=
@CWE.APIControl.other_guarantee_excludes

theorem case_475_guarded_control : (
open CWE in ∀ guard : Bool, ∃ c : APIControl Bool, UndefinedBehaviorForInputToAPI c ∧ c.designated = some guard ∧ c.behavior guard = .defined
) :=
@CWE.APIControl.guarded_calls_can_satisfy

theorem case_475_documented_value_partition : (
open CWE in ∀ {V : Type} [DecidableEq V] (v : V) (control : Bool) (domain : V → Prop) (atValue otherwise : APIBehavior), domain v → (∃ x, domain x ∧ x ≠ v) → (UndefinedBehaviorForInputToAPI (APIControl.twoClause v control domain atValue otherwise) ↔ control = true ∧ otherwise = .undefined)
) :=
@CWE.APIControl.twoClause_condition_iff

end VulnologyTests.Proofs.ApiControlContract
