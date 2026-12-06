import Vulnology.CWE.PointerAllocationSize

namespace VulnologyTests.Proofs.PointerAllocationSize

theorem case_467_to_131_pointer_width_consumed_by_this_buffer : (
open CWE CWE.PointerExpressionProtocol in ∀ {Buffer : Type} {program : Program} {environment : Environment} {request : Request}
      {target : Buffer} {needed : Nat} {receipt : Option (BufferAllocationUse Buffer)},
    SizeofPointerInsteadOfPointee (sizeModel program environment request) () →
    receipt = some ⟨request, target, (environment.pointerBytes : Int)⟩ →
    environment.pointerBytes < needed →
    IncorrectBufferSize (allocationSize program environment request target needed receipt) ()
) :=
@CWE.PointerExpressionProtocol.undersizedPointerResultUsedForAllocation

end VulnologyTests.Proofs.PointerAllocationSize
