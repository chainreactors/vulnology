import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE62UnixHardLink

/-! CWE-64, Variant. Shortcut processing is actual API behavior, not a .lnk
suffix test. The original name may resolve through an intermediate shortcut. -/
namespace CWE

abbrev WindowsShortcutFollowing (m : LinkAccess Request Name Resource Link) (request : Request) : Prop :=
  m.Failure (fun platform kind => platform = .windows ∧ kind = .shortcut) m.attempts request

theorem windowsShortcut_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : WindowsShortcutFollowing m request) : ImproperLinkResolution m request :=
  linkFailure_implies_improperLinkResolution h

end CWE
