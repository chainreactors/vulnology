import Vulnology.CWE.FunctionUsePolicy

namespace VulnologyTests.Proofs.FunctionUsePolicy

theorem case_242_to_1177_prohibited_call : (
open CWE in ∀ {Scope Request Function Usage Environment Outcome : Type} [DecidableEq Scope] [DecidableEq Function]
    (calls : FunctionUse Request Function Usage Environment Outcome)
    (policy : ProhibitedCode.Policy Scope Function) (uses : List (ProhibitedCode.Use Scope Request Function))
    (request : Request),
  (∀ target, calls.inScope request → calls.ObservedCall request target → ⟨policy.scope, request, target⟩ ∈ uses) →
  (∀ target, calls.ObservedCall request target → calls.contract.InherentlyDangerous target →
    policy.rules.filter (fun row => row.1 == target) = [(target, .prohibited)]) →
  UseOfInherentlyDangerousFunction calls request → UseOfProhibitedCode policy uses
) :=
fun calls policy uses request => CWE.FunctionUse.prohibited_call calls calls.contract.InherentlyDangerous policy uses request

theorem case_676_to_1177_prohibited_call : (
open CWE in ∀ {Scope Request Function Usage Environment Outcome : Type} [DecidableEq Scope] [DecidableEq Function]
    (calls : FunctionUse Request Function Usage Environment Outcome)
    (policy : ProhibitedCode.Policy Scope Function) (uses : List (ProhibitedCode.Use Scope Request Function))
    (request : Request),
  (∀ target, calls.inScope request → calls.ObservedCall request target → ⟨policy.scope, request, target⟩ ∈ uses) →
  (∀ target, calls.ObservedCall request target → calls.contract.PotentiallyDangerous target →
    policy.rules.filter (fun row => row.1 == target) = [(target, .prohibited)]) →
  UseOfPotentiallyDangerousFunction calls request → UseOfProhibitedCode policy uses
) :=
fun calls policy uses request => CWE.FunctionUse.prohibited_call calls calls.contract.PotentiallyDangerous policy uses request

end VulnologyTests.Proofs.FunctionUsePolicy
