import Vulnology.CWE.ResourceReleaseRules

namespace CWE

theorem MissingHandleRelease.missingResource {m : HandleManagement Handle Moment}
    {handle : Handle} {site : Moment} (h : MissingHandleRelease m handle site) :
    MissingResourceRelease m.release handle site := h.1

theorem MissingHandleRelease.improperRelease {m : HandleManagement Handle Moment}
    {handle : Handle} {site : Moment} (h : MissingHandleRelease m handle site) :
    ImproperResourceRelease m.release handle site :=
  missingResourceRelease_implies_improperResourceRelease h.missingResource

end CWE
