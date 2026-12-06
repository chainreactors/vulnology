import Vulnology.CWE.NeutralizationExamples

/-! Filtering is bound to the actual source and the same forwarded output.
Stable occurrence identities distinguish surviving original instances from
newly created syntax and from instances on unrelated outputs. -/
namespace CWE

universe u v w x y

structure SpecialElementFiltering (Input : Type u) (Wire : Type v) (Meaning : Type w) where
  elements : SpecialElementFlow Input Wire Meaning
  source : Input → Wire
  mustFilter : Input → Prop
  applied : Input → Wire → Wire → Prop
  forwarded : Input → Wire → Prop

abbrev SpecialElementFiltering.FailureAt (f : SpecialElementFiltering Input Wire Meaning)
    (input : Input) (wire : Wire) : Prop :=
  f.mustFilter input ∧ f.forwarded input wire ∧ ∃ outcome, SpecialElementChange f.elements input wire outcome

abbrev SpecialElementFiltering.IncompleteAt (f : SpecialElementFiltering Input Wire Meaning)
    (input : Input) (wire : Wire) : Prop :=
  f.FailureAt input wire ∧ f.applied input (f.source input) wire ∧
    f.elements.special input (f.source input)

structure FilteringInstances (Input : Type u) (Wire : Type v) (Meaning : Type w)
    (Occurrence : Type x) (Element : Type y) where
  filtering : SpecialElementFiltering Input Wire Meaning
  occurs : Wire → Occurrence → Element → Prop
  mustRemove : Input → Element → Prop
  occurrenceSpecial : ∀ input wire occurrence element,
    mustRemove input element → occurs wire occurrence element → filtering.elements.special input wire

abbrev FilteringInstances.Remains (f : FilteringInstances Input Wire Meaning Occurrence Element)
    (input : Input) (wire : Wire) (occurrence : Occurrence) (element : Element) : Prop :=
  f.occurs (f.filtering.source input) occurrence element ∧ f.occurs wire occurrence element ∧
    f.mustRemove input element

abbrev FilteringInstances.Removed (f : FilteringInstances Input Wire Meaning Occurrence Element)
    (input : Input) (wire : Wire) (occurrence : Occurrence) (element : Element) : Prop :=
  f.occurs (f.filtering.source input) occurrence element ∧ ¬ f.occurs wire occurrence element

theorem FilteringInstances.removed_and_remaining_distinct
    {f : FilteringInstances Input Wire Meaning Occurrence Element} {input : Input} {wire : Wire}
    {removed kept : Occurrence} {element : Element}
    (gone : f.Removed input wire removed element) (left : f.Remains input wire kept element) :
    removed ≠ kept := by
  rintro rfl
  exact gone.2 left.2.1

end CWE
