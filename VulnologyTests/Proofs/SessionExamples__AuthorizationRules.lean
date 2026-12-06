import VulnologyExamples.SessionExamples
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.SessionExamples__AuthorizationRules

theorem case_1462_missing_idle_timeout_still_enforces_the_absolute_expiry : (
open CWE CWE.SessionProtocol CWE.SessionExamples in
  let req := { login with timeouts := ⟨none, some 20⟩ }
  let created := uncheckedEstablish initial req
  let s := { original with timeouts := req.timeouts }
  let access : AccessControl Unit := ⟨fun _ => True, fun _ => ¬ s.Expired absolute.moment,
    fun _ => ¬ s.Expired absolute.moment, fun _ => (handle created absolute).protectedValue > created.protectedValue⟩
  ImproperSessionManagement (managementModel req created s uncheckedEstablish handle) false ∧
    s.Expired absolute.moment ∧ ¬ ImproperAccessControl access ()
) :=
open CWE CWE.SessionProtocol CWE.SessionExamples in by
  refine ⟨bad_creation_is_management_defect, by decide, ?_⟩
  apply conformingControl_has_no_improperAccess (fun _ _ specified => specified)
  intro _ _ granted
  exact False.elim ((by decide : ¬ (0 : Nat) > 0) granted)

end VulnologyTests.Proofs.SessionExamples__AuthorizationRules
