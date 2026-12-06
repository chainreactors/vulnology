import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CardinalityEvidence

namespace CWE.AggregateMembers

inductive Kind where
  | primitive
  | nonPrimitive
  deriving DecidableEq

structure Inventory (Field DataType : Type) where
  used : Bool
  fields : List (Field × DataType)
  classifications : List (DataType × Kind)

inductive CountError (DataType : Type) where
  | missingType (type : DataType)
  | ambiguousType (type : DataType)
  deriving DecidableEq

def Inventory.count {Field DataType : Type} [DecidableEq DataType] (inventory : Inventory Field DataType) : Except (CountError DataType) Nat := do
  let kinds ← inventory.fields.mapM fun (_, type) =>
    CheckedInput.lookupUnique (.missingType type) (.ambiguousType type) type inventory.classifications
  return (kinds.filter (· == .nonPrimitive)).length

def Inventory.Complete {Field DataType : Type} [DecidableEq DataType] (inventory : Inventory Field DataType) : Prop :=
  CardinalityEvidence.uniqueKeys inventory.fields ∧
  CardinalityEvidence.uniqueKeys inventory.classifications ∧ inventory.count.toOption.isSome = true

instance {Field DataType : Type} [DecidableEq Field] [DecidableEq DataType] (inventory : Inventory Field DataType) :
    Decidable inventory.Complete := by
  unfold Inventory.Complete
  infer_instance

end CWE.AggregateMembers

namespace CWE

/-- A used aggregate exceeds the approved maximum number of immediate fields
with a non-primitive type. Two fields of the same type are two fields. -/
def AggregateWithExcessiveNonPrimitiveMembers {Field DataType : Type} [DecidableEq DataType]
    (inventory : AggregateMembers.Inventory Field DataType) (approvedMaximum : Nat) : Prop :=
  inventory.used = true ∧ ∃ actual ∈ inventory.count.toOption, approvedMaximum < actual

instance {Field DataType : Type} [DecidableEq DataType] (inventory : AggregateMembers.Inventory Field DataType)
    (approvedMaximum : Nat) : Decidable (AggregateWithExcessiveNonPrimitiveMembers inventory approvedMaximum) := by
  unfold AggregateWithExcessiveNonPrimitiveMembers
  infer_instance

end CWE
