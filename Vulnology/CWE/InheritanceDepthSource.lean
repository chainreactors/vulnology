import Vulnology.Theories.Material
import Vulnology.CWE.CWE1074ExcessiveInheritanceDepth

namespace CWE.DirectInheritance.Source

structure ClassDeclaration where
  site : Nat
  name : String
  base : Option Nat
  deriving Lean.FromJson, DecidableEq

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  classes : List ClassDeclaration
  deriving Lean.FromJson

def Inventory.hierarchy (input : Inventory) : Hierarchy Nat :=
  ⟨input.classes.map ClassDeclaration.site,
   input.classes.filterMap fun row => row.base.map fun base => (row.site, base)⟩

def Inventory.locationsWithin (input : Inventory) (size : Nat) : Prop :=
  (input.classes.map ClassDeclaration.name).Nodup ∧ ∀ row ∈ input.classes, row.site < size

instance (input : Inventory) (size : Nat) : Decidable (input.locationsWithin size) := by
  unfold Inventory.locationsWithin
  infer_instance

end CWE.DirectInheritance.Source
