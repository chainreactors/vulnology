import Vulnology.CWE.NullPointerExecution
import Vulnology.CWE.UncheckedNullModel

/-! Optional return/check/source-flow adapter over the actual pointer read
context. Standalone NULL dereference semantics need no return-value chain. -/
namespace CWE.NullPointerProtocol

abbrev ReadContext.returnChecks (context : ReadContext program environment) : ReturnValueCheck Call Nullable where
  inScope := fun call => call ∈ context.before.calls
  returned := Call.value
  requiresCheck := fun call _ => match call.function with | .lookup _ => True | _ => False
  exceptional := fun call _ => call.status = .failure
  check := fun call value => match lookupCheck context.before.checks call.occurrence with
    | none => none
    | some checked => if checked.value = value then some checked.exceptional else none

abbrev ReadContext.chainModel (context : ReadContext program environment) : NullReturnChain Call Read Nullable Nat where
  returns := context.returnChecks
  dereference := context.model
  order := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩
  invoked := fun call => call ∈ context.before.calls
  canFailWithNull := fun call => match call.function with | .lookup _ => True | _ => False
  failed := fun call => call.status = .failure
  callAt := fun call moment => call ∈ context.before.calls ∧ moment = call.occurrence
  dereferenceAt := fun site moment => site = context.execution ∧ moment = context.execution.occurrence
  flows := fun call pointer site => site = context.execution ∧
    context.execution.source = some call.occurrence ∧ call.value = some pointer ∧ context.execution.pointer = pointer

end CWE.NullPointerProtocol
