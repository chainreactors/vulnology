import Vulnology.Mod.SpecialElementFiltering
import Vulnology.CWE.CWE796MarkerRelativeFiltering

/-! CWE-797, Variant. The actual selection rule uses absolute positions and
misses original required instances outside those positions. -/
namespace CWE

abbrev AbsolutePositionFiltering (f : LocatedFiltering Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  LocationLimitedFiltering f input ∧ ∃ positions, f.locations = .absolute positions

theorem absolutePositionFiltering_implies_locationLimitedFiltering
    {f : LocatedFiltering Input Wire Meaning Occurrence Element} {input : Input}
    (h : AbsolutePositionFiltering f input) : LocationLimitedFiltering f input := h.1

end CWE
