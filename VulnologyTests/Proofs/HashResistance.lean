import Vulnology.CWE.HashResistance

namespace VulnologyTests.Proofs.HashResistance

theorem case_328_three_distinct_events : (
open CWE in ∀ {I D : Type} (digest : I → D) (target : D) (original x y : I), (HashProperty.success digest .preimage target x ↔ digest x = target) ∧ (HashProperty.success digest .secondPreimage original x ↔ x ≠ original ∧ digest x = digest original) ∧ (HashProperty.success digest .collision () (x,y) ↔ x ≠ y ∧ digest x = digest y)
) :=
CWE.HashProperty.success_conditions

theorem case_328_distinct_input_required : (
open CWE in ∀ {I D : Type} (digest : I → D) (x : I), ¬ HashProperty.success digest .secondPreimage x x ∧ ¬ HashProperty.success digest .collision () (x,x)
) :=
CWE.HashProperty.same_input_excluded

theorem case_328_unachievable_chance : (
open CWE in ∀ {U S R : Type} {m : HashSecurity U S R} {u s}, (∀ p, m.expected u p → ∀ r, m.reachesChance u s p r → ¬ m.withinBudget u r) → ¬ UseOfWeakHash m u s
) :=
by intro U S R m u s h; exact CWE.HashSecurity.outside_budget h

theorem case_328_use_must_select : (
open CWE in ∀ {U S R : Type} {m : HashSecurity U S R} {u s}, (¬ m.used u s) → ¬ UseOfWeakHash m u s
) :=
by intro U S R m u s h; exact CWE.HashSecurity.unselected h

theorem case_328_ordinary_use : (
open CWE in ∀ {U S R : Type} {m : HashSecurity U S R} {u s}, (∀ p, ¬ m.expected u p) → ¬ UseOfWeakHash m u s
) :=
by intro U S R m u s h; exact CWE.HashSecurity.no_expectations h

theorem case_328_same_scheme_different_budget : (
open CWE in ∃ m : HashSecurity Bool Unit Nat, UseOfWeakHash m true () ∧ ¬ UseOfWeakHash m false ()
) :=
CWE.HashSecurity.same_scheme_different_budget

end VulnologyTests.Proofs.HashResistance
