import Vulnology.Theories.Material
import Vulnology.CWE.CalculationCore

namespace CWE.EncodedInput

inductive Aspect where | alternate | mixed | unicode deriving DecidableEq

/-- Schemes belong to fragments of this received input. Canonical codec identity
is distinct from the spelling of a codec argument or a label's characters. -/
structure Model (Request Scheme Sphere Behavior : Type) where
  handling : Calculation Request Behavior
  received : Request → Prop
  encodings : Request → List Scheme
  destination : Request → Sphere
  primary : Sphere → Scheme → Prop
  valid : Sphere → Scheme → Prop
  unicodeEncoding : Scheme → Prop

def Model.qualifies (m : Model R S D B) (r : R) : Aspect → Prop
  | .alternate => ∃ s ∈ m.encodings r, ¬ m.primary (m.destination r) s ∧ m.valid (m.destination r) s
  | .mixed => ∃ s ∈ m.encodings r, ∃ t ∈ m.encodings r, s ≠ t
  | .unicode => ∃ s ∈ m.encodings r, m.unicodeEncoding s

def Model.violation (m : Model R S D B) (r : R) (kind : Aspect) :=
  m.received r ∧ m.handling.inScope r ∧ m.qualifies r kind ∧
    ∃ b, m.handling.produced r b ∧ ¬ m.handling.correct r b

end CWE.EncodedInput

namespace CWE

def ImproperHandlingOfAlternateEncoding (m : EncodedInput.Model R S D B) (r : R) := m.violation r .alternate
def ImproperHandlingOfMixedEncoding (m : EncodedInput.Model R S D B) (r : R) := m.violation r .mixed
def ImproperHandlingOfUnicodeEncoding (m : EncodedInput.Model R S D B) (r : R) := m.violation r .unicode

namespace EncodedInput

inductive Scheme where | utf8 | latin1 | ascii deriving DecidableEq, Lean.FromJson
inductive Requirement where | deliver | reject deriving DecidableEq, Lean.FromJson

structure Contents where
  schemes : List Scheme
  original : String
  actual : Option String

structure Observation extends Contents where
  primary : Option Scheme
  valid : Option (List Scheme)
  requirement : Requirement
  equivalent : List String

def Observation.sameMeaning (e : Observation) (text : String) := text = e.original ∨ text ∈ e.equivalent

instance (e : Observation) (text : String) : Decidable (e.sameMeaning text) := by unfold Observation.sameMeaning; infer_instance

def Observation.permits (e : Observation) : Option String → Prop
  | some text => e.requirement = .deliver ∧ e.sameMeaning text
  | none => e.requirement = .reject

instance (e : Observation) (value : Option String) : Decidable (e.permits value) := by
  cases value <;> unfold Observation.permits <;> infer_instance

def Observation.model (e : Observation) : Model Unit Scheme Unit (Option String) where
  handling := ⟨fun _ => True,fun _ value => value = e.actual,fun _ => e.permits,fun _ _ _ => False⟩
  received _ := True
  encodings _ := e.schemes
  destination _ := ()
  primary _ s := e.primary = some s
  valid _ s := e.valid.any (fun codes => codes.contains s) = true
  unicodeEncoding s := s = .utf8

def Observation.meaning (e : Observation) (kind : Aspect) := e.model.violation () kind

theorem Observation.meaning_iff (e : Observation) (kind : Aspect) :
    e.meaning kind ↔ e.model.qualifies () kind ∧ ¬ e.permits e.actual := by
  simp [meaning, Model.violation, model]

private instance (e : Observation) (kind : Aspect) : Decidable (e.model.qualifies () kind) := by
  cases kind <;> unfold Model.qualifies Observation.model <;> infer_instance

instance (e : Observation) (kind : Aspect) : Decidable (e.meaning kind) := decidable_of_iff _ (e.meaning_iff kind).symm

end EncodedInput
end CWE
