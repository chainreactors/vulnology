import Vulnology.CWE.HandlingObservation

/-! Actual type classification is separate from a claimed tag and from any
validation event. The approved classification may describe lexical classes,
semantic types or runtime types. Expectations may allow several types. -/
namespace CWE

structure ElementTypeHandling (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Element : Type z) (Tag : Type x) where
  observed : HandlingObservation Input Wire Meaning (List Element)
  typeOf : Input → Element → Tag
  expected : Input → Element → Tag → Prop

abbrev ElementTypeHandling.Unexpected
    (m : ElementTypeHandling Input Wire Meaning Element Tag) (input : Input) (elements : List Element) : Prop :=
  ∃ element ∈ elements, ¬ m.expected input element (m.typeOf input element)

end CWE
