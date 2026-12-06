import Vulnology.CWE.CWE344InvariantEnvironmentValue

namespace VulnologyTests.Proofs.CWE344InvariantEnvironmentValue

theorem case_344_changing_values : (
open CWE in ∀ (m : EnvironmentValueUse Nat String) (a b : Nat) (x y : String), m.selected a x → m.selected b y → x ≠ y → ¬ UseOfInvariantValueInDynamicallyChangingContext m
) :=
open CWE in fun m _ _ _ _ => m.different_values_exclude_invariance

end VulnologyTests.Proofs.CWE344InvariantEnvironmentValue
