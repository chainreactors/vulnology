import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput

namespace CWE.DirectInheritance

inductive ClassKind where
  | concrete
  | abstract
  deriving DecidableEq

inductive KindError (Class : Type) where
  | incompleteHierarchy (child : Class)
  | unclassified (base : Class)
  | ambiguousClassification (base : Class)
  deriving DecidableEq

structure ClassifiedHierarchy (Class : Type) where
  hierarchy : Hierarchy Class
  classifications : List (Class × ClassKind)

variable {Class : Type} [DecidableEq Class]

def ClassifiedHierarchy.classify (input : ClassifiedHierarchy Class) (classId : Class) :
    Except (KindError Class) ClassKind :=
  CheckedInput.lookupUnique (.unclassified classId) (.ambiguousClassification classId) classId input.classifications

/-- Complete classification is required to count all concrete bases. A
missing or ambiguous class cannot contribute a zero to the count. -/
def ClassifiedHierarchy.concreteBases (input : ClassifiedHierarchy Class) (child : Class) :
    Except (KindError Class) (List Class) := do
  let bases ← CheckedInput.require (.incompleteHierarchy child) (input.hierarchy.directParents child)
  let kinds ← bases.mapM fun base => do return (base, ← input.classify base)
  return kinds.filterMap fun (base, kind) => if kind = .concrete then some base else none

end CWE.DirectInheritance

namespace CWE

/-- Two distinct resolved immediate bases with concrete definitions suffice;
unknown kinds do not count, but cannot erase a separately established pair. -/
def MultipleInheritanceFromConcreteClasses {Class : Type} [DecidableEq Class]
    (input : DirectInheritance.ClassifiedHierarchy Class) (child : Class) : Prop :=
  ∃ bases ∈ input.hierarchy.directParents child,
    ∃ first ∈ bases, ∃ second ∈ bases, first ≠ second ∧
      (input.classify first).toOption = some .concrete ∧ (input.classify second).toOption = some .concrete

instance {Class : Type} [DecidableEq Class] (input : DirectInheritance.ClassifiedHierarchy Class) (child : Class) :
    Decidable (MultipleInheritanceFromConcreteClasses input child) := by
  unfold MultipleInheritanceFromConcreteClasses
  infer_instance

end CWE
