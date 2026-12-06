import Vulnology.Mod.ReferenceResolution
import Vulnology.Theories.DataTransform
import Vulnology.CWE.LinkAccess

/-! CWE-59, Base. Access is attempted through an actual link resolution to an
unintended resource. A completed operation is not required by this definition. -/
namespace CWE

abbrev ImproperLinkResolution (m : LinkAccess Request Name Resource Link) (request : Request) : Prop :=
  m.Failure (fun _ _ => True) m.attempts request

theorem linkFailure_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {classifies : LinkAccess.Platform → LinkAccess.Kind → Prop}
    {request : Request} (h : m.Failure classifies m.attempts request) : ImproperLinkResolution m request :=
  linkFailure_weaken (fun _ _ _ => trivial) (fun _ _ h => h) h

theorem usedLinkResolution_implies_improperLinkResolution
    {m : LinkAccess Request Name Resource Link} {classifies : LinkAccess.Platform → LinkAccess.Kind → Prop}
    {request : Request} (h : m.Failure classifies m.reference.uses request) : ImproperLinkResolution m request :=
  linkFailure_weaken (fun _ _ _ => trivial) (m.useBinding request) h

theorem usedImproperLinkResolution_implies_incorrectResolution
    {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : ImproperLinkResolution m request)
    (used : ∀ name target, m.attempts request name target → m.reference.uses request name target) :
    IncorrectlyResolvedReference m.reference request :=
  usedLinkFailure_implies_incorrectResolution
    (linkFailure_weaken (fun _ _ h => h) used h)

end CWE
