import Vulnology.CWE.PointerEnvironmentSelection

namespace VulnologyTests.Proofs.PointerEnvironmentSelection

theorem case_587_to_344_same_pointer_used_across_environments : (
open CWE CWE.PointerLiteralAssignment in ∀ {O P A E : Type} {m : PointerLiteralAssignment O P A} {nonliteral : O → P → A → Prop}
      {pointer : P} {environment : O → E} {variation : E → E → EnvironmentValueUse.Variation} {first second : O},
    FixedNonNullPointerAssignment m first →
    (∀ p a, m.assignsLiteral first p a → ¬ m.isNull a → p = pointer) →
    (∀ a, m.assignsLiteral first pointer a → ¬ m.isNull a →
      ∀ site actual, m.assigned nonliteral pointer site actual → actual = a) →
    (∃ a, m.assigned nonliteral pointer second a) →
    environment first ≠ environment second →
    variation (environment first) (environment second) ≠ .stable →
    UseOfInvariantValueInDynamicallyChangingContext (m.selection nonliteral pointer environment variation)
) :=
@CWE.PointerLiteralAssignment.literalAssignmentAcrossEnvironments

theorem case_587_and_344_address_selected_in_changing_environments : (
open CWE CWE.PointerLiteralAssignment CWE.PointerLiteralAssignment.Examples in FixedNonNullPointerAssignment source false ∧
      UseOfInvariantValueInDynamicallyChangingContext (comparison (some 1) .permitted)
) :=
@CWE.PointerLiteralAssignment.Examples.invariant

theorem case_587_other_environment_selects_different_address : (
open CWE CWE.PointerLiteralAssignment CWE.PointerLiteralAssignment.Examples in FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison (some 2) .permitted)
) :=
@CWE.PointerLiteralAssignment.Examples.resolvedDifferently

theorem case_587_no_assignment_in_second_environment : (
open CWE CWE.PointerLiteralAssignment CWE.PointerLiteralAssignment.Examples in FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison none .required)
) :=
@CWE.PointerLiteralAssignment.Examples.onlyOneAssignment

theorem case_587_address_has_stable_environment_policy : (
open CWE CWE.PointerLiteralAssignment CWE.PointerLiteralAssignment.Examples in FixedNonNullPointerAssignment source false ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison (some 1) .stable)
) :=
@CWE.PointerLiteralAssignment.Examples.stablePolicy

end VulnologyTests.Proofs.PointerEnvironmentSelection
