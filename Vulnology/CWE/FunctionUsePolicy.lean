import Vulnology.Mod.FunctionUse
import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE.FunctionUse

theorem prohibited_call {Scope Request Function Usage Environment Outcome : Type}
    [DecidableEq Scope] [DecidableEq Function]
    (calls : FunctionUse Request Function Usage Environment Outcome)
    (risk : Function → Prop) (policy : ProhibitedCode.Policy Scope Function)
    (uses : List (ProhibitedCode.Use Scope Request Function)) (request : Request)
    (recorded : ∀ target, calls.inScope request → calls.ObservedCall request target →
      ⟨policy.scope, request, target⟩ ∈ uses)
    (forbidden : ∀ target, calls.ObservedCall request target → risk target →
      policy.rules.filter (fun row => row.1 == target) = [(target, .prohibited)])
    (observed : calls.inScope request ∧ ∃ target, calls.ObservedCall request target ∧ risk target) :
    UseOfProhibitedCode policy uses := by
  obtain ⟨scope, target, invoked, classified⟩ := observed
  exact prohibited_use_at_site (recorded target scope invoked) (forbidden target invoked classified)

end CWE.FunctionUse
