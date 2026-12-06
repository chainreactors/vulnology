import Vulnology.Theories.Material
import Vulnology.CWE.CWE1164IrrelevantCode
import Vulnology.Theories.ExecutionBehavior
import Vulnology.CWE.StatementReachabilitySource
import Vulnology.Theories.SourceEdit

namespace CWE.IrrelevantCode.Source

open SourceFlow

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  statements : List SourceFlow.Statement
  edges : List SourceFlow.Edge
  reached_blocks : List Nat
  removable_spans : List SourceEdit.Span
  deriving Lean.FromJson

def Inventory.controlFlow (input : Inventory) : StatementReachability.Source.Inventory :=
  ⟨input.format, input.language, input.source_sha256, input.function, input.start_byte,
    input.end_byte, input.statements.map SourceFlow.Statement.site, input.reached_blocks, input.edges⟩

def Inventory.wellFormed (input : Inventory) (size : Nat) : Prop :=
  input.controlFlow.wellFormed size ∧
    (∀ row ∈ input.statements, row.within input.start_byte input.end_byte size) ∧
    (input.removable_spans.map SourceEdit.Span.start_byte).Nodup ∧
    (∀ span ∈ input.removable_spans, span.start_byte ∈ input.controlFlow.statements ∧
      span.start_byte < span.end_byte ∧ span.end_byte ≤ input.end_byte)

instance (input : Inventory) (size : Nat) : Decidable (input.wellFormed size) := by
  unfold Inventory.wellFormed
  infer_instance

def Inventory.outgoing (input : Inventory) (block : Nat) : List SourceFlow.Edge :=
  input.edges.filter (fun edge => edge.origin == block)

/-- Reparse the actual edited source. Retain the same bindings and accesses at
every surviving statement, and every outgoing edge from the original closed
region. Deleting an unreachable declaration is excluded by the frontend: its
lexical binding can affect earlier code even though its initializer is dead. -/
def Inventory.certifies (before after : Inventory) (span : SourceEdit.Span) : Prop :=
  span ∈ before.removable_spans ∧ before.controlFlow.certifies span.start_byte ∧
    after.language = before.language ∧ after.function = before.function ∧
    after.start_byte = before.start_byte ∧ after.end_byte = before.end_byte ∧
    after.statements = before.statements.filter (fun row => row.site != span.start_byte) ∧
    (∀ block ∈ before.reached_blocks, before.outgoing block = after.outgoing block)

instance (before after : Inventory) (span : SourceEdit.Span) : Decidable (before.certifies after span) := by
  unfold Inventory.certifies
  infer_instance

/-- The CFG controls possible program counters; the effect relation supplies
arbitrary actual data, events, errors and branch feasibility at retained code.
It is shared by both versions, not silently replaced by a no-op evaluator. -/
def Inventory.step {Value Event : Type} (input : Inventory)
    (effects : (Nat × Value) → Event → (Nat × Value) → Prop)
    (before : Nat × Value) (event : Event) (after : Nat × Value) : Prop :=
  SourceFlow.Edge.mk before.1 after.1 ∈ input.edges ∧ effects before event after

def Inventory.removal {Value Event : Type} (before after : Inventory) (selected : Nat)
    (effects : (Nat × Value) → Event → (Nat × Value) → Prop) :
    CodeRemoval Value Nat (TransitionSystem.Behavior (Nat × Value) Event) where
  occurs site := site ∈ before.controlFlow.statements
  original value := TransitionSystem.Produces (before.step effects) (0, value)
  without site value behavior := site = selected ∧ TransitionSystem.Produces (after.step effects) (0, value) behavior

theorem Inventory.removal_preserves {Value Event : Type} {before after : Inventory} {span : SourceEdit.Span}
    (checked : before.certifies after span)
    (effects : (Nat × Value) → Event → (Nat × Value) → Prop) :
    CWE.IrrelevantCode (before.removal after span.start_byte effects) span.start_byte := by
  obtain ⟨_, ⟨present, entry, closed, _⟩, _, _, _, _, _, outgoing⟩ := checked
  refine ⟨present, ?_⟩
  intro value behavior
  have equalBehavior := TransitionSystem.produces_iff_of_agreement
    (original := before.step effects) (edited := after.step effects)
    (region := fun state => state.1 ∈ before.reached_blocks)
    (fun s _ t edge member => closed ⟨s.1, t.1⟩ edge.1 member)
    (fun s e t member => by
      have same := outgoing s.1 member
      have edges : SourceFlow.Edge.mk s.1 t.1 ∈ before.edges ↔ SourceFlow.Edge.mk s.1 t.1 ∈ after.edges := by
        have members : SourceFlow.Edge.mk s.1 t.1 ∈ before.outgoing s.1 ↔
            SourceFlow.Edge.mk s.1 t.1 ∈ after.outgoing s.1 := by rw [same]
        simpa [Inventory.outgoing] using members
      exact and_congr edges Iff.rfl)
    (initial := (0, value)) entry behavior
  exact ⟨fun run => ⟨rfl, equalBehavior.mp run⟩, fun run => equalBehavior.mpr run.2⟩

end CWE.IrrelevantCode.Source
