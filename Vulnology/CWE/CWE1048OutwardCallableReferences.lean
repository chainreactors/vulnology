import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CardinalityEvidence

namespace CWE.OutwardReferences

inductive ObjectKind (Context : Type) where
  | application (context : Context)
  | other
  deriving DecidableEq

structure Inventory (Object Context : Type) where
  callable : Object
  objects : List (Object × ObjectKind Context)
  references : List Object

inductive ResolutionError (Object : Type) where
  | missingObject (object : Object)
  | ambiguousObject (object : Object)
  | callableNotInApplication (object : Object)
  deriving DecidableEq

def Inventory.targets {Object Context : Type} [DecidableEq Object] [DecidableEq Context]
    (inventory : Inventory Object Context) : Except (ResolutionError Object) (List Object) := do
  let resolve := fun object =>
    CheckedInput.lookupUnique (.missingObject object) (.ambiguousObject object) object inventory.objects
  let .application origin ← resolve inventory.callable | .error (.callableNotInApplication inventory.callable)
  let resolved ← inventory.references.mapM fun target => do
    let kind ← resolve target
    return (target, kind)
  return (resolved.filterMap fun (target, kind) =>
    match kind with
    | .application context => if context ≠ origin then some target else none
    | .other => none).eraseDups

def Inventory.Complete {Object Context : Type} [DecidableEq Object] [DecidableEq Context] (inventory : Inventory Object Context) : Prop :=
  CardinalityEvidence.uniqueKeys inventory.objects ∧ inventory.targets.toOption.isSome = true

instance {Object Context : Type} [DecidableEq Object] [DecidableEq Context] (inventory : Inventory Object Context) :
    Decidable inventory.Complete := by
  unfold Inventory.Complete
  infer_instance

end CWE.OutwardReferences

namespace CWE

/-- Count distinct external application objects actually referenced by this
callable. References at multiple sites to the same object count once. -/
def CallableWithExcessiveOutwardReferences {Object Context : Type} [DecidableEq Object] [DecidableEq Context]
    (inventory : OutwardReferences.Inventory Object Context) (approvedMaximum : Nat) : Prop :=
  ∃ targets ∈ inventory.targets.toOption, approvedMaximum < targets.length

instance {Object Context : Type} [DecidableEq Object] [DecidableEq Context] (inventory : OutwardReferences.Inventory Object Context)
    (approvedMaximum : Nat) : Decidable (CallableWithExcessiveOutwardReferences inventory approvedMaximum) := by
  unfold CallableWithExcessiveOutwardReferences
  infer_instance

end CWE
