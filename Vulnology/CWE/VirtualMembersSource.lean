import Vulnology.Theories.Material
import Vulnology.Mod.VirtualMembers
import Vulnology.CWE.ConcreteBasesSource

namespace CWE.DirectInheritance.Source

structure CppVirtualClass extends CppClassDeclaration where
  polymorphic : Bool
  declares_destructor : Bool
  destructor_virtual_as_written : Bool
  deriving Lean.FromJson

structure CppVirtualInventory where
  format : String
  language : String
  source_sha256 : String
  classes : List CppVirtualClass
  deriving Lean.FromJson

def CppVirtualInventory.declarations (input : CppVirtualInventory) : CppInventory :=
  ⟨input.format, input.language, input.source_sha256, input.classes.map (·.toCppClassDeclaration)⟩

inductive VirtualMemberError where
  | incompleteHierarchy (classId : Nat)
  | missingBase (base : Nat)
  | inconsistentTraits (classId : Nat)
  deriving DecidableEq

/-- C++ gives a derived destructor virtual semantics when any base has a
virtual destructor. The explicit declaration bit remains independent. -/
def CppVirtualInventory.interpret (input : CppVirtualInventory) :
    Except VirtualMemberError (VirtualMembers.Model Nat) := do
  let hierarchy := input.declarations.hierarchy
  let traits ← input.classes.foldlM (fun known row => do
    let parents ← CheckedInput.require (.incompleteHierarchy row.site) (hierarchy.directParents row.site)
    let baseTraits ← parents.mapM fun parent =>
      CheckedInput.require (.missingBase parent) ((known.find? fun prior => prior.1 == parent).map Prod.snd)
    let effective := row.destructor_virtual_as_written || baseTraits.any VirtualMembers.Traits.hasVirtualDestructor
    let current : VirtualMembers.Traits := ⟨row.polymorphic, effective, row.declares_destructor && effective⟩
    if !decide current.consistent || (row.destructor_virtual_as_written && !row.declares_destructor) then
      throw (.inconsistentTraits row.site)
    return (row.site, current) :: known) ([] : List (Nat × VirtualMembers.Traits))
  return ⟨hierarchy, traits⟩

end CWE.DirectInheritance.Source
