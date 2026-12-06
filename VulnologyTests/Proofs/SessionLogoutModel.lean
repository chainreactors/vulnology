import Vulnology.CWE.SessionLogoutModel

namespace VulnologyTests.Proofs.SessionLogoutModel

theorem case_1465_to_1464_refinement : (
open CWE in ∀ {Occurrence Session Identity Evidence Actor Moment : Type} {m : SessionLogoutInvalidation Occurrence Session Identity Evidence Actor Moment} {creation trigger session}
    (defect : ImproperSessionInvalidationAfterLogout m creation trigger session),
  ImproperSessionInvalidation m.invalidation creation trigger session
) :=
@CWE.logoutInvalidation_implies_improperInvalidation

end VulnologyTests.Proofs.SessionLogoutModel
