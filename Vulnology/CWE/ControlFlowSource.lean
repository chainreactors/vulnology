import Vulnology.Theories.Material
import Vulnology.CWE.MccabeComplexity

namespace CWE.ControlFlowGraph.Source

structure Block where
  id : Nat
  walk : List Nat
  deriving Lean.FromJson

structure Arc where
  id : Nat
  origin : Nat
  destination : Nat
  deriving Lean.FromJson

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  blocks : List Block
  arcs : List Arc
  deriving Lean.FromJson

def Inventory.graph (input : Inventory) : Graph Nat Nat :=
  ⟨input.blocks.map (fun block => (block.id, ⟨0, block.walk⟩)),
    input.arcs.map fun arc => ⟨arc.id, arc.origin, arc.destination⟩⟩

/-- Entry and exit are synthetic. Every other block identity is its source
byte offset plus two, inside the bound function body. -/
def Inventory.locationsWithin (input : Inventory) (size : Nat) : Prop :=
  0 < input.start_byte ∧ input.start_byte ≤ input.end_byte ∧ input.end_byte < size ∧
    (input.blocks.any (fun block => block.id == 0)) = true ∧
    (input.blocks.any (fun block => block.id == 1)) = true ∧
    (input.blocks.all fun block => decide
      (block.id < 2 ∨ input.start_byte ≤ block.id - 2 ∧ block.id - 2 < input.end_byte)) = true

instance (input : Inventory) (size : Nat) : Decidable (input.locationsWithin size) := by
  unfold Inventory.locationsWithin
  infer_instance

end CWE.ControlFlowGraph.Source
