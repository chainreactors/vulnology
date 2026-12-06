import Vulnology.CWE.HandleReleaseParents

namespace VulnologyTests.Proofs.HandleReleaseParents

theorem case_775_missing_resource : (
open CWE in ∀ {D T : Type} {m : HandleManagement D T} {d : D} {t : T}, MissingHandleRelease m d t → MissingResourceRelease m.release d t
) :=
@CWE.MissingHandleRelease.missingResource

theorem case_775_improper_release : (
open CWE in ∀ {D T : Type} {m : HandleManagement D T} {d : D} {t : T}, MissingHandleRelease m d t → ImproperResourceRelease m.release d t
) :=
@CWE.MissingHandleRelease.improperRelease

end VulnologyTests.Proofs.HandleReleaseParents
