/-! Pointer arithmetic is an operation even when its native result is undefined.
Its mathematical displacement identifies the intended location; it does not
invent a usable native pointer, a return value or a memory access. -/
namespace CWE

structure PointerOffset (Occurrence : Type u) (Pointer : Type v) where
  inScope : Occurrence → Prop
  advances : Occurrence → Pointer → Int → Nat → Prop
  validBase : Occurrence → Pointer → Prop
  position : Pointer → Int
  permitted : Occurrence → Pointer → Int → Prop

def PointerOffset.target (m : PointerOffset Occurrence Pointer) (pointer : Pointer)
    (amount : Int) (stride : Nat) : Int := m.position pointer + amount * (stride : Int)

end CWE
