import Vulnology.Mod.SpecialElementFiltering
import Vulnology.CWE.CWE795LocationLimitedFiltering

/-! CWE-796, Variant. The actual selection rule uses positions relative to a
bound marker, not an arbitrary output described as marker-relative. -/
namespace CWE

abbrev MarkerRelativeFiltering (f : LocatedFiltering Input Wire Meaning Occurrence Element)
    (input : Input) : Prop :=
  LocationLimitedFiltering f input ∧ ∃ marker offsets, f.locations = .relative marker offsets

theorem markerRelativeFiltering_implies_locationLimitedFiltering
    {f : LocatedFiltering Input Wire Meaning Occurrence Element} {input : Input}
    (h : MarkerRelativeFiltering f input) : LocationLimitedFiltering f input := h.1

end CWE
