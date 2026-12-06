import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE59LinkResolution

/-! CWE-62, Variant. The encountered object is an actual UNIX hard link. -/
namespace CWE

abbrev UnixHardLinkAccess (m : LinkAccess Request Name Resource Link) (request : Request) : Prop :=
  m.Failure (fun platform kind => platform = .unix ∧ kind = .hard) m.attempts request

theorem unixHardLink_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : UnixHardLinkAccess m request) : ImproperLinkResolution m request :=
  linkFailure_implies_improperLinkResolution h

end CWE
