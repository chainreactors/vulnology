import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ErrorMessageProvenanceRuntime
import Vulnology.CWE.ErrorHandlingPolicyInterpretation

namespace CWE.ErrorHandlingPolicyRuntime

theorem nonstandard_inspection (execution : ActualRun) (observation : Nat × CodeReport)
    (actual : producedCodeReport execution observation)
    (nonempty : observation.2.bodies ≠ []) (missing : standardized observation.2 = false) :
    MissingStandardizedErrorHandling (standardModel execution) observation := by
  refine ⟨actual,actual,nonempty,?_⟩
  rintro ⟨strategy,_,used⟩
  have present : (strategy.id,true) ∈ observation.2.conformance := used
  have success : standardized observation.2 = true := List.any_eq_true.mpr ⟨(strategy.id,true),present,rfl⟩
  rw [missing] at success
  cases success

theorem run_failed (code available requests state reason) (failed : state.failure = some reason) :
    run (evaluate code) available requests state = state := by
  induction requests with
  | nil => rfl
  | cons request rest ih => simpa only [run,evaluate_failed code available request state reason failed] using ih

theorem truthful_reply_excludes_392 (execution : ActualRun) (occurrence : Nat)
    (reported : ∀ response, producedResponse execution occurrence response →
      historicalSignal execution (occurrence,response) = some true) :
    ¬ MissingReportOfErrorCondition (producerModel execution) occurrence := by
  apply failure_signal_excludes_392
  rintro event ⟨index,response⟩ ⟨same,_,actual⟩
  cases same
  exact reported response actual

theorem custom_reply_excludes_756 (execution : ActualRun) (occurrence : Nat)
    (custom : ∀ response, producedResponse execution occurrence response →
      (match response.page with | none => false | some page => customized page.factory) = true) :
    ¬ MissingCustomErrorPage (pageModel execution) occurrence := by
  rintro ⟨_,event,⟨index,response⟩,audience,_,⟨same,_,_,_,actual⟩,missing⟩
  cases same
  have present := custom response actual
  change some (match response.page with | none => false | some page => customized page.factory) = some false at missing
  rw [present] at missing
  contradiction

end CWE.ErrorHandlingPolicyRuntime
