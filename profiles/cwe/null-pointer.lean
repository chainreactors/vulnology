/-! A real pointer dereference and its independently approved expectation of
validity. Explicit NULL is distinct from unknown observation, an absent return,
a pointer comparison, pointer formation and a refused pre-call guard. -/
namespace CWE

structure PointerDereference (Site : Type u) (Pointer : Type v) where
  inScope : Site → Prop
  dereferences : Site → Pointer → Prop
  expectedValid : Site → Pointer → Prop
  isNull : Pointer → Prop

end CWE
