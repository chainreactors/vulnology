import Vulnology.CWE.CommunicationOrigin
import Vulnology.CWE.DataAuthenticity
import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.EndpointRestriction

namespace CWE

def OriginValidation.authenticity (m : OriginValidation R P) (valid accepts rejected : R → Prop) : DataAuthenticity R :=
  ⟨m.validation, valid, accepts, rejected⟩

theorem origin_causes_invalid_intake {m : OriginValidation R P} {r} {valid accepts rejected : R → Prop}
    (h : OriginValidationError m r) (intake : accepts r) (invalid : ¬ valid r) (caused : rejected r) :
    InsufficientVerificationOfDataAuthenticity (m.authenticity valid accepts rejected) r :=
  ⟨h.1,h.2,intake,invalid,caused⟩

theorem invalid_origin_effective_access {m : OriginValidation R P} {r} (access : AccessControl R)
    (h : OriginValidationError m r) (accepted : m.site.check r = some true)
    (scope : m.site.inScope r → access.inScope r)
    (policy : access.intended r → m.validSource r (m.source r))
    (effect : m.site.check r = some true → access.effective r) : ImproperAccessControl access r := by
  apply unauthorizedAccess_implies_improperAccessControl
  exact ⟨scope h.1.1, fun allowed => OriginValidation.invalid_of_accepted_error h accepted (policy allowed), effect accepted⟩

/-- A missed origin check on genuine, freely accessible data can leave both
data authenticity and access control intact. -/
theorem genuine_public_receipt : ∃ (m : OriginValidation Unit Unit) (a : AccessControl Unit),
    OriginValidationError m () ∧ ¬ InsufficientVerificationOfDataAuthenticity
      (m.authenticity (fun _ => True) (fun _ => True) (fun _ => False)) () ∧ ¬ ImproperAccessControl a () := by
  let m : OriginValidation Unit Unit :=
    ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => (), fun _ _ => True⟩
  let a : AccessControl Unit := ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
  exact ⟨m,a,⟨⟨trivial,trivial,trivial⟩,Decision.absent_not_correct _⟩,DataAuthenticity.valid_receipt trivial,
    conformingControl_has_no_improperAccess (fun _ _ _ => trivial) (fun _ _ _ => trivial) ()⟩

theorem incoming_unintended_peer {m : IncomingChannel R C A P} {r c a} (e : EndpointRestriction R C P)
    (h : ImproperVerificationOfSourceOfCommunicationChannel m r c a)
    (established : m.establishedFor r c a → e.established r c) (sensitive : e.protectedOperation r c)
    (admitted : e.admits r c (m.origin.source (r,c,a)))
    (accepted : m.origin.site.check (r,c,a) = some true)
    (policy : e.intended r c (m.origin.source (r,c,a)) → m.origin.validSource (r,c,a) (m.origin.source (r,c,a))) :
    ImproperRestrictionOfChannelToIntendedEndpoints e r := by
  exact ⟨c, established h.1, sensitive, _, admitted, fun intended =>
    OriginValidation.invalid_of_accepted_error h.2 accepted (policy intended)⟩

theorem outgoing_unintended_peer {m : OutgoingChannel R C A S} {r c a} (e : EndpointRestriction R C P)
    (h : IncorrectlySpecifiedDestinationInCommunicationChannel m r c a)
    (established : m.createdFor r c a → e.established r c) (sensitive : e.protectedOperation r c)
    (effective : ¬ m.correct r a (m.specified r c a) → ∃ p, e.admits r c p ∧ ¬ e.intended r c p) :
    ImproperRestrictionOfChannelToIntendedEndpoints e r :=
  ⟨c, established h.1, sensitive, effective h.2⟩

/-- A valid initiator may face an absent check, or a protected client may use
the wrong alias for an actor yet still reach only its intended endpoint. -/
theorem channel_faults_with_contained_peers :
    ∃ (i : IncomingChannel Unit Unit Unit Unit) (o : OutgoingChannel Unit Unit Unit Bool)
      (e : EndpointRestriction Unit Unit Unit),
      ImproperVerificationOfSourceOfCommunicationChannel i () () () ∧
      IncorrectlySpecifiedDestinationInCommunicationChannel o () () () ∧
      e.established () () ∧ e.protectedOperation () () ∧ e.admits () () () ∧
      ¬ ImproperRestrictionOfChannelToIntendedEndpoints e () := by
  let i : IncomingChannel Unit Unit Unit Unit := ⟨fun _ _ _ => True,
    ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => (), fun _ _ => True⟩⟩
  let o : OutgoingChannel Unit Unit Unit Bool := ⟨fun _ _ _ => True, fun _ _ _ => true, fun _ _ s => s = false⟩
  let e : EndpointRestriction Unit Unit Unit := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩
  exact ⟨i,o,e,⟨trivial,⟨trivial,trivial,trivial⟩,Decision.absent_not_correct _⟩,
    ⟨trivial,Bool.noConfusion⟩, trivial,trivial,trivial,contained_peers_exclude_923 (fun _ _ _ _ _ => trivial)⟩

end CWE
