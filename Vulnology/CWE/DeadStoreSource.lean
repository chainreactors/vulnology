import Vulnology.Theories.Material
import Vulnology.CWE.CWE563DeadStore
import Vulnology.Theories.SourceFlowEvidence

namespace CWE.DeadStore.Source

open SourceFlow

structure Certificate where
  site : Nat
  binding : Nat
  statement : Nat
  reached_blocks : List Nat
  deriving Lean.FromJson, DecidableEq

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  statements : List Statement
  edges : List Edge
  certificates : List Certificate
  deriving Lean.FromJson

def Inventory.blocks (input : Inventory) : List Nat :=
  0 :: 1 :: input.statements.map (fun row => row.site + 2)

def Inventory.wellFormed (input : Inventory) (size : Nat) : Prop :=
  0 < input.start_byte ∧ input.start_byte ≤ input.end_byte ∧ input.end_byte < size ∧
    (input.statements.map Statement.site).Nodup ∧
    (∀ row ∈ input.statements, row.within input.start_byte input.end_byte size) ∧
    (∀ edge ∈ input.edges, edge.origin ∈ input.blocks ∧ edge.destination ∈ input.blocks) ∧
    (∀ certificate ∈ input.certificates, certificate.reached_blocks.Nodup ∧
      ∀ block ∈ certificate.reached_blocks, block ∈ input.blocks)

instance (input : Inventory) (size : Nat) : Decidable (input.wellFormed size) := by
  unfold Inventory.wellFormed
  infer_instance

def Inventory.reads (input : Inventory) (block binding : Nat) : Prop :=
  ∃ row ∈ input.statements, row.site + 2 = block ∧ ∃ access ∈ row.reads, access.binding = binding

def Inventory.writes (input : Inventory) (block binding : Nat) : Prop :=
  ∃ row ∈ input.statements, row.site + 2 = block ∧ ∃ access ∈ row.writes, access.binding = binding

instance (input : Inventory) (block binding : Nat) : Decidable (input.reads block binding) := by
  unfold Inventory.reads
  infer_instance

instance (input : Inventory) (block binding : Nat) : Decidable (input.writes block binding) := by
  unfold Inventory.writes
  infer_instance

def Inventory.execution (input : Inventory) : StoredValueFlow Nat Unit Nat Nat where
  assigned statement binding := input.writes (statement + 2) binding
  afterAssignment statement state := Edge.mk (statement + 2) state ∈ input.edges
  step origin _ destination := Edge.mk origin destination ∈ input.edges
  reads := input.reads
  writes := input.writes

/-- A proposed region is untrusted: check the actual assignment, every initial
successor, every edge while the value survives, and absence of reads even at
the overwriting statement. Never trust a producer's Boolean "dead" label. -/
def Inventory.certifies (input : Inventory) (certificate : Certificate) : Prop :=
  (∃ row ∈ input.statements, row.site = certificate.statement ∧
    Access.mk certificate.site certificate.binding ∈ row.writes) ∧
  (∀ edge ∈ input.edges, edge.origin = certificate.statement + 2 → edge.destination ∈ certificate.reached_blocks) ∧
  (∀ edge ∈ input.edges, edge.origin ∈ certificate.reached_blocks →
    ¬ input.writes edge.origin certificate.binding → edge.destination ∈ certificate.reached_blocks) ∧
  (∀ block ∈ certificate.reached_blocks, ¬ input.reads block certificate.binding)

instance (input : Inventory) (certificate : Certificate) : Decidable (input.certifies certificate) := by
  unfold Inventory.certifies
  infer_instance

theorem Inventory.deadStore {input : Inventory} {certificate : Certificate}
    (witness : input.certifies certificate) :
    AssignmentWithoutUse input.execution certificate.statement certificate.binding := by
  obtain ⟨⟨row, present, site, written⟩, starts, closed, unread⟩ := witness
  constructor
  · exact ⟨row, present, congrArg (· + 2) site, ⟨⟨certificate.site, certificate.binding⟩, written, rfl⟩⟩
  · apply StoredValueFlow.invariant_excludes_use (region := (· ∈ certificate.reached_blocks))
    · intro state edge
      exact starts ⟨certificate.statement + 2, state⟩ edge rfl
    · intro before _ after edge member notWritten
      exact closed ⟨before, after⟩ edge member notWritten
    · exact unread

end CWE.DeadStore.Source
