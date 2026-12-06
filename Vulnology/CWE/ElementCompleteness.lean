import Vulnology.Mod.StructuralHandling
import Vulnology.CWE.OccurrenceBounds

/-! Completeness refers to required components of a particular actual element.
Absence of the whole element is not a fabricated incomplete-element witness.
Arbitrary component multiplicities reuse distinct physical occurrence counts. -/
namespace CWE

structure ElementCompleteness (Input : Type u) (Wire : Type v) (Meaning : Type w) (Element : Type z) where
  observed : HandlingObservation Input Wire Meaning (List Element)
  components : Input → Element → List SyntaxOccurrence
  required : Input → Element → OccurrenceBounds

abbrev ElementCompleteness.Missing (m : ElementCompleteness Input Wire Meaning Element)
    (input : Input) (elements : List Element) : Prop :=
  ∃ element ∈ elements, (m.required input element).Missing (m.components input element)

def ElementCompleteness.structuralHandling (m : ElementCompleteness Input Wire Meaning Element)
    (related : Input → List Element → Prop) : StructuralHandling Input Wire Meaning Element where
  observed := m.observed
  related := related

structure StructuralElementCompleteness (Input : Type u) (Wire : Type v) (Meaning : Type w) (Element : Type z) where
  elements : ElementCompleteness Input Wire Meaning Element
  structural : Input → Element → Prop

abbrev StructuralElementCompleteness.Missing
    (m : StructuralElementCompleteness Input Wire Meaning Element) (input : Input) (elements : List Element) : Prop :=
  ∃ element ∈ elements, m.structural input element ∧
    (m.elements.required input element).Missing (m.elements.components input element)

def StructuralElementCompleteness.structuralHandling
    (m : StructuralElementCompleteness Input Wire Meaning Element) : StructuralHandling Input Wire Meaning Element :=
  m.elements.structuralHandling (fun input elements => ∃ element ∈ elements, m.structural input element)

end CWE
