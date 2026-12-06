/-! Actual literal pointer assignments, separately from computations that
merely return an address. Null/zero interpretation is approved by the host. -/
namespace CWE

structure PointerLiteralAssignment (Occurrence : Type u) (Pointer : Type v) (Address : Type w) where
  inScope : Occurrence → Prop
  assignsLiteral : Occurrence → Pointer → Address → Prop
  isNull : Address → Prop


end CWE
