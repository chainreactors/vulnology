import Vulnology.CWE.BufferBounds

/-! A real function return and its independently approved buffer/range contract.
Returning a pointer does not imply a read, write or later dereference. Pointer
identity and NULL interpretation belong to the host's explicit source model. -/
namespace CWE

structure PointerReturn (Call : Type u) (Pointer : Type v) (Buffer : Type w) where
  inScope : Call → Prop
  expectedBuffer : Call → Buffer
  returnsPointer : Call → Pointer → Prop
  withinExpectedBuffer : Buffer → Pointer → Prop

end CWE
