import Vulnology.Mod.SpecialElementFiltering
import Vulnology.CWE.FilterLocations

/-! CWE-795, Base. Actual filtering obeys a location restriction, and an
original required instance outside those selected positions survives on the
same incorrectly interpreted forwarded output. -/
namespace CWE

abbrev LocationLimitedFiltering (f : LocatedFiltering Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  f.instances.filtering.elements.flow.inScope input ∧ f.instances.filtering.elements.received input ∧
    ∃ wire, f.instances.filtering.IncompleteAt input wire ∧ f.ObeysLocations input wire ∧
      ∃ occurrence element, f.instances.Remains input wire occurrence element ∧
        ¬ f.locations.Matches input (f.position input occurrence)

theorem locationLimitedFiltering_implies_incompleteInstances
    {f : LocatedFiltering Input Wire Meaning Occurrence Element} {input : Input}
    (h : LocationLimitedFiltering f input) : IncompleteInstanceFiltering f.instances input := by
  rcases h with ⟨scope, received, wire, incomplete, _, occurrence, element, left, _⟩
  exact ⟨scope, received, wire, incomplete, occurrence, element, left⟩

theorem allRequiredLocationsCovered_excludes_locationLimitedFiltering
    {f : LocatedFiltering Input Wire Meaning Occurrence Element} {input : Input}
    (covered : ∀ occurrence element,
      f.instances.occurs (f.instances.filtering.source input) occurrence element →
        f.instances.mustRemove input element → f.locations.Matches input (f.position input occurrence)) :
    ¬ LocationLimitedFiltering f input := by
  rintro ⟨_, _, _, _, _, occurrence, element, left, missed⟩
  exact missed (covered occurrence element left.1 left.2.2)

end CWE
