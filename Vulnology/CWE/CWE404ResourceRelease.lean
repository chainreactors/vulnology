import Vulnology.CWE.ResourceLifetime

/-! CWE-404, Class. A due release has not been completed correctly by the
approved boundary. Successful release and a correct release are distinct. -/
namespace CWE

abbrev ImproperResourceRelease (r : ResourceRelease Resource Moment)
    (resource : Resource) (observed : Moment) : Prop :=
  r.history.inScope resource observed ∧ r.releaseDue resource observed ∧
    ¬ ∃ released, r.history.AtOrBefore released observed ∧
      r.history.released resource released ∧ r.correctRelease resource released

end CWE
