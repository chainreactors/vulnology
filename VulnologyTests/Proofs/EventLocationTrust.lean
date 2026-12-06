import Vulnology.CWE.EventLocationTrust

namespace VulnologyTests.Proofs.EventLocationTrust

theorem case_360_independently_verified_sender : (
open CWE in ∀ {E L S : Type} (m : EventLocationTrust E L S) {e}, (∀ s, m.mayPresent e (m.location e) s → Decision.Sound (m.origin.validation.property (e,s)) (m.origin.site.check (e,s))) → ¬ TrustOfSystemEventData m e
) :=
by apply CWE.EventLocationTrust.independent_sender_check

theorem case_360_private_location : (
open CWE in ∀ {E L S : Type} (m : EventLocationTrust E L S) {e}, (∀ s, m.mayPresent e (m.location e) s → m.origin.validation.property (e,s)) → ¬ TrustOfSystemEventData m e
) :=
by apply CWE.EventLocationTrust.private_location

theorem case_360_invalid_event_intake : (
open CWE in ∀ {E L S : Type} (m : EventLocationTrust E L S) {e} (valid accepts rejected : E × S → Prop), TrustOfSystemEventData m e → (∃ s, m.exposed e s ∧ (m.locationGrantsControl e (m.location e) → accepts (e,s)) ∧ ¬ valid (e,s) ∧ rejected (e,s)) → ∃ s, InsufficientVerificationOfDataAuthenticity (m.origin.authenticity valid accepts rejected) (e,s)
) :=
by apply CWE.EventLocationTrust.invalid_intake

theorem case_360_genuine_notifications : (
open CWE in ∃ m : EventLocationTrust Unit Unit Bool, TrustOfSystemEventData m () ∧ ∀ s, ¬ InsufficientVerificationOfDataAuthenticity (m.origin.authenticity (fun _ => True) (fun _ => True) (fun _ => False)) ((),s)
) :=
by apply CWE.EventLocationTrust.genuine_notifications

end VulnologyTests.Proofs.EventLocationTrust
