import Vulnology.CWE.ResourceLifetime

/-! CWE-672, Class. Actual use/access/operation follows release, expiration or
revocation of the same resource lifetime. An invalidation alone is not use. -/
namespace CWE

abbrev OperationAfterRelease (h : ResourceHistory Resource Moment)
    (resource : Resource) (current : Moment) : Prop :=
  h.inScope resource current ∧ h.operates resource current ∧
    ∃ invalidated, h.before invalidated current ∧ h.Invalidated resource invalidated

end CWE
