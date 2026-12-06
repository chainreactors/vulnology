import VulnologyExamples.FunctionRiskExamples

namespace VulnologyTests.Proofs.FunctionRiskExamples

theorem function_risk_inherent : (
open CWE CWE.FunctionExamples in contract.InherentlyDangerous .unbounded
) :=
CWE.FunctionExamples.unbounded_inherent

theorem function_risk_potential : (
open CWE CWE.FunctionExamples in contract.PotentiallyDangerous .bounded
) :=
CWE.FunctionExamples.bounded_potential

theorem function_risk_safe_uses : (
open CWE CWE.FunctionExamples in ∀ {usage}, usage.limit < usage.capacity → contract.SafeUse .bounded usage
) :=
CWE.FunctionExamples.bounded_safe_use

theorem function_risk_bounded_not_inherent : (
open CWE CWE.FunctionExamples in ¬ contract.InherentlyDangerous .bounded
) :=
CWE.FunctionExamples.bounded_not_inherent

theorem function_risk_unbounded_not_potential : (
open CWE CWE.FunctionExamples in ¬ contract.PotentiallyDangerous .unbounded
) :=
CWE.FunctionExamples.unbounded_not_potential

theorem function_risk_actual_call : (
open CWE CWE.FunctionExamples in ∀ request, (calls unchecked).ObservedCall request .unbounded
) :=
CWE.FunctionExamples.unbounded_actual_call

theorem function_risk_unchecked_242 : (
open CWE CWE.FunctionExamples in ∀ request, UseOfInherentlyDangerousFunction (calls unchecked) request
) :=
CWE.FunctionExamples.unchecked_is_242

theorem function_risk_short_safe : (
open CWE CWE.FunctionExamples in ¬ (calls unchecked).UnsafeCall ⟨4, 0⟩
) :=
CWE.FunctionExamples.short_unbounded_call_is_safe

theorem function_risk_long_unsafe : (
open CWE CWE.FunctionExamples in (calls unchecked).UnsafeCall ⟨1, 1⟩
) :=
CWE.FunctionExamples.long_unbounded_call_unsafe

theorem function_risk_repair_excludes_242 : (
open CWE CWE.FunctionExamples in ∀ request, ¬ UseOfInherentlyDangerousFunction (calls repaired) request
) :=
CWE.FunctionExamples.repaired_excludes_242

theorem function_risk_repair_calls_safe : (
open CWE CWE.FunctionExamples in ∀ request, ¬ (calls repaired).UnsafeCall request
) :=
CWE.FunctionExamples.repaired_calls_safe

theorem function_risk_safe_use_676 : (
open CWE CWE.FunctionExamples in UseOfPotentiallyDangerousFunction (calls repaired) ⟨4, 0⟩
) :=
CWE.FunctionExamples.safe_use_still_676

theorem function_risk_bad_limit_676 : (
open CWE CWE.FunctionExamples in UseOfPotentiallyDangerousFunction (calls badLimit) ⟨1, 1⟩
) :=
CWE.FunctionExamples.bad_limit_is_676

theorem function_risk_bad_limit_unsafe : (
open CWE CWE.FunctionExamples in (calls badLimit).UnsafeCall ⟨1, 1⟩
) :=
CWE.FunctionExamples.bad_limit_is_unsafe

theorem function_risk_no_call_242 : (
open CWE CWE.FunctionExamples in ∀ request, ¬ UseOfInherentlyDangerousFunction (calls (fun _ => none)) request
) :=
CWE.FunctionExamples.no_call_no_242

theorem function_risk_no_call_676 : (
open CWE CWE.FunctionExamples in ∀ request, ¬ UseOfPotentiallyDangerousFunction (calls (fun _ => none)) request
) :=
CWE.FunctionExamples.no_call_no_676

theorem function_risk_wrong_result : (
open CWE CWE.FunctionExamples in ¬ UseOfInherentlyDangerousFunction wrongResult ⟨4, 0⟩
) :=
CWE.FunctionExamples.call_must_match_execution

theorem function_risk_no_use_inherent : (
open CWE CWE.FunctionExamples in ∀ function, ¬ noUses.InherentlyDangerous function
) :=
CWE.FunctionExamples.no_use_not_inherent

theorem function_risk_no_use_potential : (
open CWE CWE.FunctionExamples in ∀ function, ¬ noUses.PotentiallyDangerous function
) :=
CWE.FunctionExamples.no_use_not_potential

theorem function_risk_no_execution_potential : (
open CWE CWE.FunctionExamples in ∀ function, ¬ noEnvironments.PotentiallyDangerous function
) :=
CWE.FunctionExamples.no_execution_not_potential

theorem function_risk_no_execution_inherent : (
open CWE CWE.FunctionExamples in ¬ noEnvironments.InherentlyDangerous .unbounded
) :=
CWE.FunctionExamples.no_execution_not_inherent

theorem function_risk_same_request_both : (
open CWE CWE.FunctionExamples in UseOfInherentlyDangerousFunction bothCalls ⟨4, 0⟩ ∧ UseOfPotentiallyDangerousFunction bothCalls ⟨4, 0⟩
) :=
CWE.FunctionExamples.different_targets_can_have_both_classifications

theorem function_risk_restricted_source_safe : (
open CWE CWE.FunctionExamples in fixedSource.SafeUse .unbounded ⟨1, 0⟩
) :=
CWE.FunctionExamples.restricted_source_safe_use

theorem function_risk_domain_matters : (
open CWE CWE.FunctionExamples in ¬ fixedSource.InherentlyDangerous .unbounded
) :=
CWE.FunctionExamples.approved_environment_changes_guarantee

theorem function_risk_selection_not_call : (
open CWE CWE.FunctionExamples in unchecked 4 = some ⟨.unbounded, ⟨4, 0⟩⟩ ∧ ¬ UseOfInherentlyDangerousFunction selectedOnly ⟨4, 0⟩
) :=
CWE.FunctionExamples.selection_is_not_execution

theorem function_risk_safe_call_api_risk : (
open CWE CWE.FunctionExamples in UseOfPotentiallyDangerousFunction (calls repaired) ⟨4, 0⟩ ∧ ¬ (calls repaired).UnsafeCall ⟨4, 0⟩
) :=
⟨CWE.FunctionExamples.safe_use_still_676, CWE.FunctionExamples.repaired_calls_safe ⟨4, 0⟩⟩

theorem function_risk_zero_rejected : (
open CWE CWE.FunctionExamples in execute repaired ⟨0, 100⟩ = none
) :=
by rfl

theorem function_risk_size_correct : (
open CWE CWE.FunctionExamples in execute repaired ⟨4, 100⟩ = some ⟨.bounded, ⟨4, 3⟩, 100, 4⟩
) :=
by rfl

end VulnologyTests.Proofs.FunctionRiskExamples
