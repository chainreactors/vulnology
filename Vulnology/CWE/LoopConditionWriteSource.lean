import Vulnology.Theories.Material
import Vulnology.Theories.SourceFlowEvidence
import Vulnology.CWE.CWE1095LoopConditionWrite

namespace CWE.LoopConditionWrite.Source

structure Loop where
  site : Nat
  reads : List SourceFlow.Access
  writes : List SourceFlow.Access
  deriving Lean.FromJson

structure Inventory where
  format : String
  language : String
  source_sha256 : String
  function : String
  start_byte : Nat
  end_byte : Nat
  loops : List Loop
  deriving Lean.FromJson

def Inventory.resolved (input : Inventory) : List (LoopConditionWrite.Loop Nat Nat) :=
  let convert : SourceFlow.Access → LoopConditionWrite.Access Nat Nat := fun access => ⟨access.site, access.binding⟩
  input.loops.map fun loop => ⟨loop.site, loop.reads.map convert, loop.writes.map convert⟩

def Inventory.locationsWithin (input : Inventory) (size : Nat) : Prop :=
  0 < input.start_byte ∧ input.start_byte ≤ input.end_byte ∧ input.end_byte < size ∧
  (input.loops.map Loop.site).Nodup ∧
  (input.loops.all fun loop => decide (
    input.start_byte ≤ loop.site ∧ loop.site < input.end_byte ∧
    ((loop.reads ++ loop.writes).all fun access =>
      decide (loop.site < access.site ∧ access.site < input.end_byte ∧ access.binding < size)) = true)) = true

instance (input : Inventory) (size : Nat) : Decidable (input.locationsWithin size) := by
  unfold Inventory.locationsWithin
  infer_instance

end CWE.LoopConditionWrite.Source
