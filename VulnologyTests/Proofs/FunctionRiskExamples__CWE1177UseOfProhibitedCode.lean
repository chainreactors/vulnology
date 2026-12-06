import VulnologyExamples.FunctionRiskExamples
import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace VulnologyTests.Proofs.FunctionRiskExamples__CWE1177UseOfProhibitedCode

theorem case_242_risk_with_other_function_prohibited : (
open CWE CWE.FunctionExamples in
  let policy : ProhibitedCode.Policy Unit API := ⟨(), [(.bounded, .prohibited), (.unbounded, .permitted)]⟩
  let request : Request := ⟨4, 0⟩
  UseOfInherentlyDangerousFunction (calls unchecked) request ∧ ¬ UseOfProhibitedCode policy [⟨(), request, .unbounded⟩]
) :=
open CWE.FunctionExamples in ⟨unchecked_is_242 _, by decide⟩

theorem case_676_risk_with_other_function_prohibited : (
open CWE CWE.FunctionExamples in
  let policy : ProhibitedCode.Policy Unit API := ⟨(), [(.unbounded, .prohibited), (.bounded, .permitted)]⟩
  let request : Request := ⟨4, 0⟩
  UseOfPotentiallyDangerousFunction (calls repaired) request ∧ ¬ UseOfProhibitedCode policy [⟨(), request, .bounded⟩]
) :=
open CWE.FunctionExamples in ⟨safe_use_still_676, by decide⟩

end VulnologyTests.Proofs.FunctionRiskExamples__CWE1177UseOfProhibitedCode
