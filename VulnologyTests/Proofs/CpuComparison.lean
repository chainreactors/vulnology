import Vulnology.CWE.CpuComparison

namespace VulnologyTests.Proofs.CpuComparison

theorem case_1176_unmeasured : (
open CWE CWE.CPUComparison in (⟨true, true, true, none, some 3⟩ : Observation).assess = .error .missingActualCost
) :=
rfl

theorem case_1176_comparison_sound : (
open CWE CWE.CPUComparison in ∀ (o : Observation) (verdict : Bool) (x y : Nat), o.compatible x y → o.assess = .ok verdict → (verdict = true ↔ InefficientCPUComputation (CPUComputation.comparison o.ran o.available o.suitable x y) () false)
) :=
open CWE CWE.CPUComparison in fun _ _ x y compatible result => Observation.sound x y compatible result

theorem case_1176_missing_alternative : (
open CWE CWE.CPUComparison in (⟨true, true, true, some 10, none⟩ : Observation).assess = .error .missingAlternativeCost
) :=
open CWE CWE.CPUComparison in rfl

theorem case_1176_unavailable_without_costs : (
open CWE CWE.CPUComparison in (⟨true, false, true, none, none⟩ : Observation).assess = .ok false
) :=
open CWE CWE.CPUComparison in rfl

theorem case_1176_observed_cheaper : (
open CWE CWE.CPUComparison in (⟨true, true, true, some 10, some 3⟩ : Observation).assess = .ok true
) :=
open CWE CWE.CPUComparison in rfl

theorem case_1176_observed_tie : (
open CWE CWE.CPUComparison in (⟨true, true, true, some 0, some 0⟩ : Observation).assess = .ok false
) :=
open CWE CWE.CPUComparison in rfl

theorem case_1176_missing_cost_audited : (
open CWE CWE.CPUComparison in let o : Observation := ⟨true, true, true, none, some 3⟩; o.execute 5 [⟨2, .ok false⟩] = (.error .missingActualCost, [⟨2, .ok false⟩, ⟨5, .error .missingActualCost⟩])
) :=
open CWE CWE.CPUComparison in rfl

end VulnologyTests.Proofs.CpuComparison
