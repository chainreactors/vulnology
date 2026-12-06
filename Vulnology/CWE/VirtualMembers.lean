import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput

namespace CWE.VirtualMembers

structure Traits where
  hasVirtualFunction : Bool
  hasVirtualDestructor : Bool
  declaresVirtualDestructor : Bool
  deriving DecidableEq

def Traits.consistent (traits : Traits) : Prop :=
  (traits.hasVirtualDestructor = true → traits.hasVirtualFunction = true) ∧
    (traits.declaresVirtualDestructor = true → traits.hasVirtualDestructor = true)

instance (traits : Traits) : Decidable traits.consistent := by
  unfold Traits.consistent
  infer_instance

inductive Error (Class : Type) where
  | missingTraits (classId : Class)
  | ambiguousTraits (classId : Class)
  | inconsistentTraits (classId : Class)
  deriving DecidableEq

structure Model (Class : Type) where
  hierarchy : DirectInheritance.Hierarchy Class
  traits : List (Class × Traits)

def Model.traitsFor {Class : Type} [DecidableEq Class] (model : Model Class) (classId : Class) :
    Except (Error Class) Traits := do
  let traits ← CheckedInput.lookupUnique (.missingTraits classId) (.ambiguousTraits classId) classId model.traits
  if traits.consistent then return traits
  throw (.inconsistentTraits classId)

end CWE.VirtualMembers
