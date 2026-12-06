import Vulnology.CWE.CWE805IncorrectBufferLength

namespace VulnologyTests.Proofs.CWE805IncorrectBufferLength

theorem case_805_to_119_refinement : (
open CWE in ∀ {Request : Type} {Buffer : Type} {Operation : Type}
  {m : SequentialBufferAccess Request Buffer Operation} {request : Request},
  IncorrectBufferAccessLength m request → ImproperBufferBounds m.access request
) :=
@CWE.incorrectBufferLength_implies_improperBounds

end VulnologyTests.Proofs.CWE805IncorrectBufferLength
