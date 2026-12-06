import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.CWE65WindowsHardLink

/-! CWE-1386, Base (official status: Incomplete). An actual Windows junction
or mount-point resolution is used to open an object outside the control sphere.
Resource identity is generic enough for files, directories or other objects. -/
namespace CWE

abbrev JunctionMountPointOperation (m : LinkAccess Request Name Resource Link) (request : Request) : Prop :=
  m.Failure (fun platform kind => platform = .windows ∧ (kind = .junction ∨ kind = .mountPoint))
    m.reference.uses request

theorem junctionMountPoint_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : JunctionMountPointOperation m request) : ImproperLinkResolution m request :=
  usedLinkResolution_implies_improperLinkResolution h

theorem junctionMountPoint_implies_incorrectResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : JunctionMountPointOperation m request) : IncorrectlyResolvedReference m.reference request :=
  usedLinkFailure_implies_incorrectResolution h

end CWE
