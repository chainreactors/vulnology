import Vulnology.CWE.PointerOffsetRelations

namespace VulnologyTests.Proofs.PointerOffsetRelations

theorem case_823_to_119_refinement : (
open CWE in ∀ {Occurrence : Type} {Pointer : Type}
  {Buffer : Type} {m : PointerOffset Occurrence Pointer} {access : BufferAccess Occurrence Buffer}
  {occurrence : Occurrence},
  OutOfRangePointerOffset m occurrence →
    access.inScope occurrence →
      ∀ (binding : Pointer → Buffer),
        (∀ (pointer : Pointer) (amount : Int) (stride : Nat),
            m.advances occurrence pointer amount stride →
              m.validBase occurrence pointer →
                access.reads occurrence (binding pointer) (m.target pointer amount stride) ∨
                  access.writes occurrence (binding pointer) (m.target pointer amount stride)) →
          (∀ (pointer : Pointer) (offset : Int),
              BufferPositionValid (access.extent (binding pointer)) offset →
                m.permitted occurrence pointer offset) →
            ImproperBufferBounds access occurrence
) :=
@CWE.outOfRangeOffset_with_access_implies_improperBounds

end VulnologyTests.Proofs.PointerOffsetRelations
