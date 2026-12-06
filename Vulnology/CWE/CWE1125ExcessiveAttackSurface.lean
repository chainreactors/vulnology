import Vulnology.CWE.CWE1120QuantitativeComplexity
import Vulnology.Theories.CheckedInput

namespace CWE.AttackSurface

/-- Exposure is measured at an independently selected deployment boundary.
Unknown reachability is an evidence gap, not a private interface. -/
inductive Reachability where
  | disabled
  | internalOnly
  | reachesBoundary
  | unknown
  deriving DecidableEq

structure Interface (Id Kind : Type) where
  id : Id
  kind : Kind
  reachability : Reachability

structure Approval (Kind : Type) where
  weights : List (Kind × Nat)
  maximum : Nat

inductive Error (Id Kind : Type) where
  | duplicateInterface (id : Id)
  | unknownReachability (id : Id)
  | missingWeight (kind : Kind)
  | ambiguousWeight (kind : Kind)
  deriving DecidableEq

/-- Measure the approved inventory using weights for boundary-reachable
interfaces. Each canonical interface identity contributes at most once. -/
def measure {Id Kind : Type} [DecidableEq Id] [DecidableEq Kind]
    (approval : Approval Kind) (interfaces : List (Interface Id Kind)) : Except (Error Id Kind) Nat := do
  let (_, total) ← interfaces.foldlM (fun (seen, total) item => do
    if item.id ∈ seen then throw (.duplicateInterface item.id)
    let weight ← match item.reachability with
      | .disabled | .internalOnly => pure 0
      | .unknown => throw (.unknownReachability item.id)
      | .reachesBoundary =>
          CheckedInput.lookupUnique (.missingWeight item.kind) (.ambiguousWeight item.kind) item.kind approval.weights
    return (item.id :: seen, total + weight)) ([], 0)
  return total

end CWE.AttackSurface

namespace CWE

def ExcessiveAttackSurface {Id Kind : Type} [DecidableEq Id] [DecidableEq Kind]
    (approval : AttackSurface.Approval Kind) (interfaces : List (AttackSurface.Interface Id Kind)) : Prop :=
  ExcessiveCodeComplexity (AttackSurface.measure approval) (fun actual limit => limit < actual)
    interfaces approval.maximum

instance {Id Kind : Type} [DecidableEq Id] [DecidableEq Kind]
    (approval : AttackSurface.Approval Kind) (interfaces : List (AttackSurface.Interface Id Kind)) :
    Decidable (ExcessiveAttackSurface approval interfaces) := by
  unfold ExcessiveAttackSurface
  infer_instance

end CWE
