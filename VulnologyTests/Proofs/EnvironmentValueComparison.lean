import Vulnology.CWE.EnvironmentValueComparison

namespace VulnologyTests.Proofs.EnvironmentValueComparison

theorem case_344_comparison : (
open CWE in ∀ c : EnvironmentValueUse.Comparison Nat String, UseOfInvariantValueInDynamicallyChangingContext c.model ↔ c.first ≠ c.second ∧ c.firstValue = c.secondValue ∧ c.variation ≠ .stable
) :=
open CWE in EnvironmentValueUse.Comparison.invariant_iff

theorem case_344_required : (
open CWE in UseOfInvariantValueInDynamicallyChangingContext (⟨2, 7, "relay", "relay", .required⟩ : EnvironmentValueUse.Comparison Nat String).model
) :=
open CWE in (EnvironmentValueUse.Comparison.invariant_iff (⟨2, 7, "relay", "relay", .required⟩ : EnvironmentValueUse.Comparison Nat String)).mpr (by decide)

theorem case_344_permitted : (
open CWE in UseOfInvariantValueInDynamicallyChangingContext (⟨2, 7, "relay", "relay", .permitted⟩ : EnvironmentValueUse.Comparison Nat String).model
) :=
open CWE in (EnvironmentValueUse.Comparison.invariant_iff (⟨2, 7, "relay", "relay", .permitted⟩ : EnvironmentValueUse.Comparison Nat String)).mpr (by decide)

theorem case_344_stable : (
open CWE in ¬ UseOfInvariantValueInDynamicallyChangingContext (⟨2, 7, "relay", "relay", .stable⟩ : EnvironmentValueUse.Comparison Nat String).model
) :=
open CWE in mt (EnvironmentValueUse.Comparison.invariant_iff (⟨2, 7, "relay", "relay", .stable⟩ : EnvironmentValueUse.Comparison Nat String)).mp (by decide)

theorem case_344_same_environment : (
open CWE in ¬ UseOfInvariantValueInDynamicallyChangingContext (⟨2, 2, "relay", "relay", .required⟩ : EnvironmentValueUse.Comparison Nat String).model
) :=
open CWE in mt (EnvironmentValueUse.Comparison.invariant_iff (⟨2, 2, "relay", "relay", .required⟩ : EnvironmentValueUse.Comparison Nat String)).mp (by decide)

theorem case_344_distinct_values : (
open CWE in ¬ UseOfInvariantValueInDynamicallyChangingContext (⟨2, 7, "relay", "worker", .required⟩ : EnvironmentValueUse.Comparison Nat String).model
) :=
open CWE in mt (EnvironmentValueUse.Comparison.invariant_iff (⟨2, 7, "relay", "worker", .required⟩ : EnvironmentValueUse.Comparison Nat String)).mp (by decide)

end VulnologyTests.Proofs.EnvironmentValueComparison
