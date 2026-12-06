namespace BinaryFloat

inductive Format where | binary32 | binary64
  deriving DecidableEq

def Format.fractionBits : Format → Nat | .binary32 => 23 | .binary64 => 52
def Format.exponentBits : Format → Nat | .binary32 => 8 | .binary64 => 11
def Format.signBit (f : Format) := 2 ^ (f.fractionBits + f.exponentBits)
def Format.width (f : Format) := f.fractionBits + f.exponentBits + 1
def Format.maxExponent (f : Format) := 2 ^ f.exponentBits - 1
def Format.bias (f : Format) := 2 ^ (f.exponentBits - 1) - 1

/-- The least positive binary64 subnormal is the common unit for both formats. -/
def scaleExponent := Format.binary64.bias + Format.binary64.fractionBits - 1
def scale : Nat := 1 <<< scaleExponent

structure Finite where
  negative : Bool
  magnitude : Nat

def Finite.units (v : Finite) : Int := if v.negative then -Int.ofNat v.magnitude else Int.ofNat v.magnitude

inductive Error where | outsideWord | nonfinite | outsideTargetRange | differentSign | notNearest
  deriving DecidableEq

def Format.fractionBase (f : Format) := 2 ^ f.fractionBits
def Format.lastFinite (f : Format) := f.maxExponent * f.fractionBase - 1
def Format.unitShift (f : Format) := scaleExponent + 1 - (f.bias + f.fractionBits)

def magnitude (f : Format) (exponent fraction : Nat) : Nat :=
  let significand := if exponent = 0 then fraction else f.fractionBase + fraction
  significand <<< (f.unitShift + exponent.pred)

def unitsAt (f : Format) (word : Nat) :=
  magnitude f (word / f.fractionBase) (word % f.fractionBase)

def decode (f : Format) (bits : Nat) : Except Error Finite := do
  let unsigned := bits % f.signBit
  if bits ≥ 2 * f.signBit then throw .outsideWord
  else if unsigned > f.lastFinite then throw .nonfinite
  else return ⟨bits ≥ f.signBit, unitsAt f unsigned⟩

def distance (x y : Nat) := (x - y) + (y - x)

def prefer (input candidate neighbor : Nat) (even : Bool) : Bool :=
  distance input candidate < distance input neighbor ||
    (even && distance input candidate == distance input neighbor)

/-- Compare the adjacent finite magnitudes. At a midpoint the low
significand bit selects the even result, including zero and exponent carries. -/
def nearest (f : Format) (input word : Nat) : Bool :=
  let wins := fun j => prefer input (unitsAt f word) (unitsAt f j) (word % 2 == 0)
  word ≤ f.lastFinite && (word == 0 || wins (word - 1)) && (word == f.lastFinite || wins (word + 1))

def narrowing (inputBits resultBits : Nat) : Except Error (Int × Int) := do
  let input ← decode .binary64 inputBits
  let result ← decode .binary32 resultBits
  let f := Format.binary32
  if input.magnitude > unitsAt f f.lastFinite then throw .outsideTargetRange
  else if input.negative != result.negative then throw .differentSign
  else if !nearest f input.magnitude (resultBits % f.signBit) then throw .notNearest
  else return (input.units, result.units)

end BinaryFloat
