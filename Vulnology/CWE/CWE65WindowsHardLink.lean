import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE64WindowsShortcut

/-! CWE-65, Variant. Windows hard-link identity is independent of symbolic-link
or shortcut processing switches. -/
namespace CWE

abbrev WindowsHardLinkAccess (m : LinkAccess Request Name Resource Link) (request : Request) : Prop :=
  m.Failure (fun platform kind => platform = .windows ∧ kind = .hard) m.attempts request

theorem windowsHardLink_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : WindowsHardLinkAccess m request) : ImproperLinkResolution m request :=
  linkFailure_implies_improperLinkResolution h

end CWE
