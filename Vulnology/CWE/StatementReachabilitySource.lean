import Vulnology.Theories.Material
import Vulnology.Theories.SourceFlowEvidence
import Vulnology.CWE.CWE561DeadCode

namespace CWE.StatementReachability.Source

open SourceFlow

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  statements : List Nat
  reached_blocks : List Nat
  edges : List Edge
  deriving Lean.FromJson

def Inventory.blocks (input : Inventory) : List Nat :=
  0 :: 1 :: input.statements.map (· + 2)

def Inventory.wellFormed (input : Inventory) (size : Nat) : Prop :=
  0 < input.start_byte ∧ input.start_byte ≤ input.end_byte ∧ input.end_byte < size ∧
    input.statements.Nodup ∧ (∀ site ∈ input.statements, input.start_byte ≤ site ∧ site < input.end_byte) ∧
    input.reached_blocks.Nodup ∧ (∀ block ∈ input.reached_blocks, block ∈ input.blocks) ∧
    (∀ edge ∈ input.edges, edge.origin ∈ input.blocks ∧ edge.destination ∈ input.blocks)

instance (input : Inventory) (size : Nat) : Decidable (input.wellFormed size) := by
  unfold Inventory.wellFormed
  infer_instance

def Inventory.execution (input : Inventory) : CodeExecution Nat Unit Nat where
  entry := (· = 0)
  step := fun origin _ destination => Edge.mk origin destination ∈ input.edges
  occurs := (· ∈ input.statements)
  atSite := fun block site => block = site + 2

def Inventory.certifies (input : Inventory) (site : Nat) : Prop :=
  site ∈ input.statements ∧ 0 ∈ input.reached_blocks ∧
    (∀ edge ∈ input.edges, edge.origin ∈ input.reached_blocks → edge.destination ∈ input.reached_blocks) ∧
    site + 2 ∉ input.reached_blocks

instance (input : Inventory) (site : Nat) : Decidable (input.certifies site) := by
  unfold Inventory.certifies
  infer_instance

theorem Inventory.deadCode {input : Inventory} {site : Nat} (witness : input.certifies site) :
    DeadCode input.execution site := by
  obtain ⟨present, entry, closed, excluded⟩ := witness
  refine invariant_excludes_statement present (safe := (· ∈ input.reached_blocks)) ?_ ?_ ?_
  · rintro state (rfl : state = 0)
    exact entry
  · intro origin _ destination edge reached
    exact closed ⟨origin, destination⟩ edge reached
  · intro block reached (equal : block = site + 2)
    exact excluded (equal ▸ reached)

end CWE.StatementReachability.Source
