import Vulnology.CWE.ErrorPageHandling
import VulnologyExamples.ErrorHandlingPolicyExamples

namespace VulnologyTests.Proofs.ErrorPageHandling__ErrorHandlingPolicyExamples

theorem case_756_and_755_framework_page_violates_the_required_custom_response : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in let m := pageModel (captured code harmlessDefault)
  let policy := fun (_ : Nat) (_ : Execution) (response : Option ((Nat × Response) × Audience)) =>
    ∃ p a, response = some (p,a) ∧ m.customized p = some true
  MissingCustomErrorPage m 0 ∧ ImproperExceptionalConditionHandling (m.handling m.encounteredError policy) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by
  have bad := nonsensitive_framework_default_still_establishes_756_without_read.1
  refine ⟨bad, ErrorPageBehavior.missingCustomPage_implies_exceptionalHandlingFailure bad (fun _ encountered => encountered) ?_⟩
  rintro r p a _ _ ⟨other, actor, equal, custom⟩
  cases equal
  exact custom

theorem case_756_harmless_default_admitted_by_the_response_contract : (
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in let m := pageModel (captured code harmlessDefault)
  MissingCustomErrorPage m 0 ∧ ¬ ImproperExceptionalConditionHandling
    (m.handling m.encounteredError (fun _ _ response => response.isSome = true)) 0
) :=
open CWE CWE.ErrorHandlingPolicyRuntime CWE.ErrorHandlingPolicyExamples in by
  refine ⟨nonsensitive_framework_default_still_establishes_756_without_read.1, correctResponses_exclude_exceptionalHandlingFailure ?_⟩
  rintro _ _ _ ⟨p, a, rfl, _⟩
  rfl

end VulnologyTests.Proofs.ErrorPageHandling__ErrorHandlingPolicyExamples
