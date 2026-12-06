import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace CWE.ServerDataAccess

inductive Efficiency where
  | efficient
  | inefficient
  deriving DecidableEq

/-- A dispatch is a concrete query occurrence. Distinct dispatches from the
same call site still count separately. Work before dispatch is not a query. -/
structure Dispatch (Scope Event Method : Type) where
  scope : Scope
  event : Event
  method : Method

inductive Error (Event Method : Type) where
  | duplicateDispatch (event : Event)
  | unknownMethod (method : Method)
  | ambiguousMethod (method : Method)
  deriving DecidableEq

/-- The policy is supplied independently of the observed workload. It assigns
efficiency by method for the selected scope and sets an inclusive maximum. -/
structure Approval (Scope Method : Type) where
  scope : Scope
  efficiency : List (Method × Efficiency)
  maximum : Nat

def inefficientCount {Scope Event Method : Type} [DecidableEq Scope] [DecidableEq Event] [DecidableEq Method]
    (approval : Approval Scope Method) (dispatches : List (Dispatch Scope Event Method)) : Except (Error Event Method) Nat := do
  let (_, count) ← dispatches.foldlM (fun (seen, count) dispatch => do
    if dispatch.scope != approval.scope then return (seen, count)
    if dispatch.event ∈ seen then throw (.duplicateDispatch dispatch.event)
    let efficiency ← CheckedInput.lookupUnique (.unknownMethod dispatch.method) (.ambiguousMethod dispatch.method)
      dispatch.method approval.efficiency
    return (dispatch.event :: seen, count + if efficiency == .inefficient then 1 else 0)) ([], 0)
  return count

end CWE.ServerDataAccess

namespace CWE

/-- Count actual inefficient dispatches for the same approved workload. An
incomplete or ambiguous measurement cannot establish an excess or compliance. -/
def ExcessiveInefficientServerDataAccesses {Scope Event Method : Type}
    [DecidableEq Scope] [DecidableEq Event] [DecidableEq Method]
    (approval : ServerDataAccess.Approval Scope Method) (dispatches : List (ServerDataAccess.Dispatch Scope Event Method)) : Prop :=
  ExcessiveCodeComplexity (ServerDataAccess.inefficientCount approval) (fun actual limit => limit < actual)
    dispatches approval.maximum

instance {Scope Event Method : Type} [DecidableEq Scope] [DecidableEq Event] [DecidableEq Method]
    (approval : ServerDataAccess.Approval Scope Method) (dispatches : List (ServerDataAccess.Dispatch Scope Event Method)) :
    Decidable (ExcessiveInefficientServerDataAccesses approval dispatches) := by
  unfold ExcessiveInefficientServerDataAccesses
  infer_instance

end CWE
