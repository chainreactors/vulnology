import Vulnology.CWE.HandlingObservation

namespace CWE

/-- A field and its associated data in one parsed message. The parser evidence
identifies the two occurrences and converts their lengths to the same unit.
The intended handling policy is scoped to this field/data association. -/
structure ParsedLength where
  field : Nat
  payload : Nat
  declared : Int
  measured : Nat

def ParsedLength.Mismatch (p : ParsedLength) : Prop := p.declared ≠ (p.measured : Int)

def ImproperLengthParameterHandling (m : HandlingObservation Input Wire Meaning ParsedLength) (i : Input) :
    Prop := m.Failure (fun _ => ParsedLength.Mismatch) i

namespace ParsedLength

/-- An actual decoded frame carries both the field and its associated payload.
A failed decode has no length observation for this rule. -/
def parsing (decode : I → Option F) (measure : F → ParsedLength) (handle : F → Option V)
    (intended : I → Option V → Prop) : HandlingObservation I F V ParsedLength where
  flow := {
    inScope := fun _ => True
    produced := fun i f => decode i = some f
    interpret := fun f v => v = handle f
    acceptable := fun i v => intended i (some v) }
  received _ := True
  observes _ f _ p := p = measure f
  intended := intended

theorem parsing_iff {decode : I → Option F} {measure : F → ParsedLength} {handle : F → Option V}
    {intended : I → Option V → Prop} {i} :
    ImproperLengthParameterHandling (parsing decode measure handle intended) i ↔
      ∃ f, decode i = some f ∧ (measure f).Mismatch ∧ ¬ intended i (handle f) := by
  constructor
  · rintro ⟨_, _, f, outcome, p, parsed, rfl, rfl, mismatch, wrong⟩
    exact ⟨f, parsed, mismatch, wrong⟩
  · rintro ⟨f, parsed, mismatch, wrong⟩
    exact ⟨trivial, trivial, f, handle f, measure f, parsed, rfl, rfl, mismatch, wrong⟩

/-- One possible protocol policy requires rejection of a mismatched frame. -/
def requiresRejection (decode : I → Option F) (measure : F → ParsedLength) (i : I) (outcome : Option V) : Prop :=
  ∀ f, decode i = some f → (measure f).Mismatch → outcome = none

theorem rejection_iff {decode : I → Option F} {measure : F → ParsedLength} {handle : F → Option V} {i} :
    ImproperLengthParameterHandling (parsing decode measure handle (requiresRejection decode measure)) i ↔
      ∃ f, decode i = some f ∧ (measure f).Mismatch ∧ handle f ≠ none := by
  rw [parsing_iff]
  constructor
  · rintro ⟨f, parsed, mismatch, wrong⟩
    exact ⟨f, parsed, mismatch, fun rejected => wrong (fun _ _ _ => rejected)⟩
  · rintro ⟨f, parsed, mismatch, accepted⟩
    exact ⟨f, parsed, mismatch, fun allowed => accepted (allowed f parsed mismatch)⟩

end ParsedLength
end CWE
