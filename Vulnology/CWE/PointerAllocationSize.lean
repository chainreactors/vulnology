import Vulnology.CWE.PointerExpressionProtocol
import Vulnology.CWE.CWE131BufferSize

namespace CWE.PointerExpressionProtocol

structure BufferAllocationUse (Buffer : Type) where
  source : Request
  target : Buffer
  amount : Int

def allocationSize (program : Program) (environment : Environment) (request : Request)
    (target : Buffer) (needed : Nat) (receipt : Option (BufferAllocationUse Buffer)) :
    BufferSizeCalculation Unit Buffer where
  calculation := {
    inScope := fun _ => True
    produced := fun _ amount => (calculation program environment request).produced () (some amount)
    correct := fun _ amount => (needed : Int) ≤ amount
    consumed := fun _ amount use => use = .resourceManagement ∧ receipt = some ⟨request, target, amount⟩ }
  target := fun _ => target
  needed := fun _ => needed
  forAllocation := fun _ buffer amount => receipt = some ⟨request, buffer, amount⟩
  correctSufficient := fun _ _ sufficient => sufficient

theorem pointerSizeOutcome {program : Program} {environment : Environment} {request : Request}
    {pointer : Pointer} {outcome : Outcome} (intended : request.action = .dataSize pointer)
    (actual : Actual program environment request (.sizeOfPointer pointer) outcome) :
    outcome = .value environment.pointerBytes := by
  cases program with
  | constant _ => cases actual
  | rejectAll => cases actual
  | interpret policy =>
    simp only [Actual, run, intended] at actual
    split at actual
    · unfold query at actual
      split at actual
      · split at actual <;> cases actual <;> rfl
      · cases actual
    · cases actual

theorem undersizedPointerResultUsedForAllocation :
    ∀ {Buffer : Type} {program : Program} {environment : Environment} {request : Request}
      {target : Buffer} {needed : Nat} {receipt : Option (BufferAllocationUse Buffer)},
    SizeofPointerInsteadOfPointee (sizeModel program environment request) () →
    receipt = some ⟨request, target, (environment.pointerBytes : Int)⟩ →
    environment.pointerBytes < needed →
    IncorrectBufferSize (allocationSize program environment request target needed receipt) () := by
  intro Buffer program environment request target needed receipt child used short
  obtain ⟨_, pointer, ⟨outcome, actual⟩, intended⟩ := child
  obtain rfl := pointerSizeOutcome intended actual
  refine ⟨trivial, (environment.pointerBytes : Int), ?_, used, ?_⟩
  · exact ⟨⟨.sizeOfPointer pointer, .value environment.pointerBytes⟩, actual, rfl⟩
  · change ¬ (needed : Int) ≤ (environment.pointerBytes : Int)
    omega

end CWE.PointerExpressionProtocol
