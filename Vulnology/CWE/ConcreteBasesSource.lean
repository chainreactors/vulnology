import Vulnology.Theories.Material
import Vulnology.CWE.CWE1055MultipleConcreteBases

namespace CWE.DirectInheritance.Source

structure CppClassDeclaration where
  site : Nat
  name : String
  abstract : Bool
  bases : List Nat
  deriving Lean.FromJson, DecidableEq

structure CppInventory where
  format : String
  language : String
  source_sha256 : String
  classes : List CppClassDeclaration
  deriving Lean.FromJson

def CppInventory.hierarchy (input : CppInventory) : Hierarchy Nat :=
  ⟨input.classes.map CppClassDeclaration.site,
    input.classes.flatMap fun row => row.bases.map fun base => (row.site, base)⟩

def CppInventory.classified (input : CppInventory) : ClassifiedHierarchy Nat :=
  ⟨input.hierarchy,
    input.classes.map fun row => (row.site, if row.abstract then .abstract else .concrete)⟩

def CppInventory.locationsWithin (input : CppInventory) (size : Nat) : Prop :=
  (input.classes.map CppClassDeclaration.name).Nodup ∧ ∀ row ∈ input.classes, row.site < size

instance (input : CppInventory) (size : Nat) : Decidable (input.locationsWithin size) := by
  unfold CppInventory.locationsWithin
  infer_instance

end CWE.DirectInheritance.Source
