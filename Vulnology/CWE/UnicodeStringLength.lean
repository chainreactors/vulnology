import Vulnology.Theories.Material
import Vulnology.CWE.CWE682IncorrectCalculation
import Vulnology.CWE.CWE135StringLength

namespace CWE.UnicodeStringLength

inductive UnitOfLength where
  | utf8Bytes | utf16Units | scalars
  deriving DecidableEq, Lean.FromJson

def UnitOfLength.measure : UnitOfLength → String → Nat
  | .utf8Bytes => String.utf8ByteSize
  | .utf16Units => fun text => (text.toList.map fun c => c.utf16Size.toNat).sum
  | .scalars => String.length

structure Observation where
  text : String
  result : Nat
  required : UnitOfLength

/-- One completed calculation. Later consumers are an independent relation
over the result, so the source adapter need not invent a sensitive use. -/
def Observation.model (o : Observation) (used : Nat → SensitiveUse → Prop) :
    StringLengthCalculation Unit String Nat where
  text _ := o.text
  multibyteCapable _ := True
  length := {
    inScope := fun (_, text) => text = o.text
    produced := fun (_, text) result => text = o.text ∧ result = o.result
    correct := fun (_, text) result => result = o.required.measure text
    consumed := fun (_, text) result use => text = o.text ∧ used result use }

def Observation.violated (o : Observation) := decide (o.result ≠ o.required.measure o.text)

theorem Observation.violated_iff (o : Observation) (used : Nat → SensitiveUse → Prop) :
    o.violated = true ↔ IncorrectMultibyteStringLength (o.model used) () := by
  simp [violated, IncorrectMultibyteStringLength, StringLengthCalculation.calculation,
    Calculation.reindex, model]

theorem Observation.unused_excludes_parent (o : Observation) :
    ¬ IncorrectCalculation (o.model (fun _ _ => False)).calculation () := by
  rintro ⟨_, _, _, _, _, _, h⟩
  exact h

end CWE.UnicodeStringLength
