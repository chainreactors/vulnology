namespace CWE

/-- A host-approved public byte substitution and its public inverse. The
bounded interpretation counts one inverse table lookup per byte. -/
structure PublicByteFormat where
  forward : UInt8 → UInt8
  backward : UInt8 → UInt8
  inverse : ∀ b, backward (forward b) = b

namespace PublicByteFormat

abbrev Bytes := List UInt8
def encode (f : PublicByteFormat) (input : Bytes) := input.map f.forward
def decode (f : PublicByteFormat) (output : Bytes) := output.map f.backward

theorem roundTrip (f : PublicByteFormat) (input : Bytes) : f.decode (f.encode input) = input := by
  induction input with
  | nil => rfl
  | cons b bs ih => simp only [encode, decode, List.map_cons] at *; rw [f.inverse, ih]

/-- The approved fixed format complements every byte; it has no secret parameter. -/
def complemented : PublicByteFormat := ⟨(~~~·), (~~~·), fun _ => UInt8.not_not⟩

end PublicByteFormat
end CWE
