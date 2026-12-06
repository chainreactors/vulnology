import Vulnology.Theories.Material
import Vulnology.Theories.CallbackBody
import Vulnology.Mod.SignalRaceRuntime

namespace CWE.SignalCallbackProgram

open SignalRaceRuntime

deriving instance Lean.FromJson for SignalRaceRuntime.Resource, SignalRaceRuntime.Context,
  SignalRaceRuntime.Operation, SignalRaceRuntime.EntryPolicy, SignalRaceRuntime.ReturnPolicy

structure Primitive where
  declaration : Nat
  action : Operation
  deriving Lean.FromJson

/-- The host supplies the two-signal dispatch environment and the atomic
semantics of external functions. The two table slots select the handlers. -/
structure Approval extends CallbackBody.Approval where
  primitives : List Primitive
  scope : Nat
  regularCode : List Operation
  entryPolicy : EntryPolicy × EntryPolicy
  onceEffect : Option Resource × Option Resource
  returnPolicy : ReturnPolicy
  deriving Lean.FromJson

inductive Error where
  | missingApproval | body (reason : CallbackBody.Error) | differentSlots
  | conflictingHandlerPolicy (declaration : Nat)
  | unsupportedStore (site : Nat) | missingPrimitive (site : Nat) | ambiguousPrimitive (site : Nat)
  deriving DecidableEq

private def body (source sr rr : String) (r : CallbackBody.Report) (p : Approval) :
    Except Error (List Operation) := do
  let observation ← (CallbackBody.inspect r source sr rr r.function p.toApproval).mapError Error.body
  let actions := p.primitives.map fun primitive => (primitive.declaration, primitive.action)
  let code ← observation.operations.mapM fun op => do
    match op.kind with
    | .store => throw (.unsupportedStore op.span.start_byte)
    | .call =>
      let site := op.target.site
      CheckedInput.lookupUnique (.missingPrimitive site) (.ambiguousPrimitive site) site actions
  return code ++ [.returnToCaller]

/-- Both reports describe the same immutable table in the same source bytes.
Its slot order binds signal identity. Two entries pointing to one definition
retain one handler identity in the execution model. -/
def inspect (source sr : String) (first second : CallbackBody.Report) (firstHash secondHash : String)
    (approval : Option Approval) : Except Error Config := do
  let p ← CheckedInput.require .missingApproval approval
  let firstCode ← body source sr firstHash first p
  let secondCode ← body source sr secondHash second p
  let slots := [first.function, second.function]
  if first.members != slots || second.members != slots then throw .differentSlots
  let aliased := first.callback.site == second.callback.site
  if aliased && (p.entryPolicy.1 != p.entryPolicy.2 || p.onceEffect.1 != p.onceEffect.2) then
    throw (.conflictingHandlerPolicy first.callback.site)
  return {
    scope := p.scope, firstSignal := some .first, secondSignal := some (if aliased then .first else .second)
    firstCode, secondCode, regularCode := p.regularCode
    firstEntry := p.entryPolicy.1, secondEntry := p.entryPolicy.2
    firstOnceEffect := p.onceEffect.1, secondOnceEffect := p.onceEffect.2, returnPolicy := p.returnPolicy }

end CWE.SignalCallbackProgram
