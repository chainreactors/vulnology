import Vulnology.CWE.PasswordEncoding
import Vulnology.CWE.PublicByteFormat
import Vulnology.Theories.ObservedCall

namespace CWE.PasswordEncoding
open PublicByteFormat

/-- The instrumented entry point supplies the calls to this particular encoder.
The independent format binds its behavior on every input, including empty data. -/
def fromPublicCalls (format : PublicByteFormat) (encoder : Bytes → Bytes) (calls : List Bytes)
    (input : Bytes) (password : Bytes → Prop) : PasswordEncoding Unit Bytes Bytes Unit Bytes where
  coding := {
    representation := {
      transformation := {
        inScope _ := True
        input _ := input
        output _ := (encoder input, ())
        performed := fun _ v out => v ∈ calls ∧ out.1 = encoder v
        required := fun _ _ => encoder ≠ format.encode }
      sourceMeaning := fun _ v meaning => v = meaning
      targetMeaning := fun _ out meaning => format.decode out.1 = meaning }
    direction := .encode }
  password := password
  weakOrTrivial := fun _ _ _ => ∀ bytes, encoder bytes = format.encode bytes

theorem public_calls_iff {format encoder calls input password} :
    WeakPasswordEncoding (fromPublicCalls format encoder calls input password) () ↔
      input ∈ calls ∧ password input ∧ ∀ bytes, encoder bytes = format.encode bytes := by
  constructor
  · rintro ⟨_, ⟨call, _⟩, _, role, weak⟩
    exact ⟨call, role, weak⟩
  · rintro ⟨call, role, weak⟩
    exact ⟨trivial, ⟨call, rfl⟩, rfl, role, weak⟩

end CWE.PasswordEncoding
