import Vulnology.CWE.EndpointRestriction
import Vulnology.CWE.AuthorizationRules

namespace CWE

theorem wrong_peer_access_implies_284 {m : EndpointRestriction O C P} {o : O}
    (access : AccessControl (C × P))
    (scope : ∀ c, m.established o c → m.protectedOperation o c → ∀ p, access.inScope (c,p))
    (intent : ∀ c p, access.intended (c,p) → m.intended o c p)
    (effective : ∀ c p, m.admits o c p → access.effective (c,p))
    (wrong : ImproperRestrictionOfChannelToIntendedEndpoints m o) :
    ∃ r, ImproperAccessControl access r := by
  obtain ⟨c, connected, operation, p, possible, unintended⟩ := wrong
  exact ⟨(c,p), unauthorizedAccess_implies_improperAccessControl
    ⟨scope c connected operation p, fun intended => unintended (intent c p intended), effective c p possible⟩⟩

/-- A client may select an unintended service even though requests to both are allowed. -/
theorem wrong_peer_with_permitted_access :
    ∃ (m : EndpointRestriction Unit Unit Bool) (access : AccessControl Bool),
      ImproperRestrictionOfChannelToIntendedEndpoints m () ∧ ∀ r, ¬ ImproperAccessControl access r := by
  let m : EndpointRestriction Unit Unit Bool := ⟨fun _ _ => True, fun _ _ => True,
    fun _ _ _ => True, fun _ _ p => p = true⟩
  let access : AccessControl Bool := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
  exact ⟨m, access, ⟨(), trivial, trivial, false, trivial, Bool.noConfusion⟩,
    conformingControl_has_no_improperAccess (fun _ _ _ => trivial) (fun _ _ _ => trivial)⟩

end CWE
