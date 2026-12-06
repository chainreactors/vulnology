import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace CWE.SelfModifyingCode

inductive Outcome where
  | rejected
  | staged
  | publishedData
  | publishedExecutableCode
  deriving DecidableEq

/-- An observation of one revision operation. `actor` identifies the executing
code owner; `target` identifies the owner of the affected code or data. -/
structure Observation (Event Owner Revision : Type) where
  event : Event
  actor : Owner
  target : Owner
  before : Revision
  after : Revision
  outcome : Outcome

inductive Error (Event : Type) where
  | duplicateObservation (event : Event)
  deriving DecidableEq

structure Approval (Owner : Type) where
  owner : Owner
  maximum : Nat

def Observation.isSelfModification {Event Owner Revision : Type} [DecidableEq Owner] [DecidableEq Revision]
    (change : Observation Event Owner Revision) (owner : Owner) : Bool :=
  change.actor == owner && change.target == owner && change.before != change.after &&
    change.outcome == .publishedExecutableCode

/-- Count published changes to the selected owner's executable code by that
same owner. Attempts, staged changes, unchanged revisions and data do not count. -/
def count {Event Owner Revision : Type} [DecidableEq Event] [DecidableEq Owner] [DecidableEq Revision]
    (owner : Owner) (trace : List (Observation Event Owner Revision)) : Except (Error Event) Nat := do
  let (_, count) ← trace.foldlM (fun (seen, count) change => do
    if change.event ∈ seen then throw (.duplicateObservation change.event)
    return (change.event :: seen, count + if change.isSelfModification owner then 1 else 0)) ([], 0)
  return count

end CWE.SelfModifyingCode

namespace CWE

def ExcessiveUseOfSelfModifyingCode {Event Owner Revision : Type}
    [DecidableEq Event] [DecidableEq Owner] [DecidableEq Revision]
    (approval : SelfModifyingCode.Approval Owner) (trace : List (SelfModifyingCode.Observation Event Owner Revision)) : Prop :=
  ExcessiveCodeComplexity (SelfModifyingCode.count approval.owner) (fun actual limit => limit < actual)
    trace approval.maximum

instance {Event Owner Revision : Type} [DecidableEq Event] [DecidableEq Owner] [DecidableEq Revision]
    (approval : SelfModifyingCode.Approval Owner) (trace : List (SelfModifyingCode.Observation Event Owner Revision)) :
    Decidable (ExcessiveUseOfSelfModifyingCode approval trace) := by
  unfold ExcessiveUseOfSelfModifyingCode
  infer_instance

end CWE
