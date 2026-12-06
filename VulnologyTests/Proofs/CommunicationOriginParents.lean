import Vulnology.CWE.CommunicationOriginParents

namespace VulnologyTests.Proofs.CommunicationOriginParents

theorem case_346_causes_invalid_intake : (
open CWE in ∀ {R P : Type} {m : OriginValidation R P} {r} {valid accepts rejected : R → Prop}, OriginValidationError m r → accepts r → ¬ valid r → rejected r → InsufficientVerificationOfDataAuthenticity (m.authenticity valid accepts rejected) r
) :=
by apply CWE.origin_causes_invalid_intake

theorem case_346_origin_enables_unauthorized_access : (
open CWE in ∀ {R P : Type} {m : OriginValidation R P} {r} (access : AccessControl R), OriginValidationError m r → m.site.check r = some true → (m.site.inScope r → access.inScope r) → (access.intended r → m.validSource r (m.source r)) → (m.site.check r = some true → access.effective r) → ImproperAccessControl access r
) :=
by apply CWE.invalid_origin_effective_access

theorem case_346_genuine_public_receipt : (
open CWE in ∃ (m : OriginValidation Unit Unit) (a : AccessControl Unit), OriginValidationError m () ∧ ¬ InsufficientVerificationOfDataAuthenticity (m.authenticity (fun _ => True) (fun _ => True) (fun _ => False)) () ∧ ¬ ImproperAccessControl a ()
) :=
by apply CWE.genuine_public_receipt

theorem case_940_incoming_admission : (
open CWE in ∀ {R C A P : Type} {m : IncomingChannel R C A P} {r c a} (e : EndpointRestriction R C P), ImproperVerificationOfSourceOfCommunicationChannel m r c a → (m.establishedFor r c a → e.established r c) → e.protectedOperation r c → e.admits r c (m.origin.source (r,c,a)) → m.origin.site.check (r,c,a) = some true → (e.intended r c (m.origin.source (r,c,a)) → m.origin.validSource (r,c,a) (m.origin.source (r,c,a))) → ImproperRestrictionOfChannelToIntendedEndpoints e r
) :=
by apply CWE.incoming_unintended_peer

theorem case_941_outgoing_admission : (
open CWE in ∀ {R C A S P : Type} {m : OutgoingChannel R C A S} {r c a} (e : EndpointRestriction R C P), IncorrectlySpecifiedDestinationInCommunicationChannel m r c a → (m.createdFor r c a → e.established r c) → e.protectedOperation r c → (¬ m.correct r a (m.specified r c a) → ∃ p, e.admits r c p ∧ ¬ e.intended r c p) → ImproperRestrictionOfChannelToIntendedEndpoints e r
) :=
by apply CWE.outgoing_unintended_peer

theorem case_940_941_contained_peers : (
open CWE in ∃ (i : IncomingChannel Unit Unit Unit Unit) (o : OutgoingChannel Unit Unit Unit Bool) (e : EndpointRestriction Unit Unit Unit), ImproperVerificationOfSourceOfCommunicationChannel i () () () ∧ IncorrectlySpecifiedDestinationInCommunicationChannel o () () () ∧ e.established () () ∧ e.protectedOperation () () ∧ e.admits () () () ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints e ()
) :=
by apply CWE.channel_faults_with_contained_peers

end VulnologyTests.Proofs.CommunicationOriginParents
