import Vulnology.CWE.AndroidIntent

namespace VulnologyTests.Proofs.AndroidIntent

theorem case_925_occurrence : (
open CWE CWE.Android in ∀ {R N A P : Type} {m : Broadcast R N A P} {r a}, ImproperIntentVerificationByBroadcastReceiver m r a ↔ (m.component r).kind = .receiver ∧ m.delivered r a ∧ m.incoming.origin.validation.Applies (m.key r a) ∧ ¬ m.CheckedSource r a
) :=
Iff.rfl

theorem case_925_decision : (
open CWE CWE.Android in ∀ (x y z : Bool) (check : Option Bool), ImproperIntentVerificationByBroadcastReceiver (observedReceiver x y z check) () () ↔ x = true ∧ (check = none ∨ check = some true ∧ y = false)
) :=
CWE.Android.receiver_decision

theorem case_925_missing : (
open CWE CWE.Android in ImproperIntentVerificationByBroadcastReceiver (observedReceiver true true true none) () ()
) :=
(CWE.Android.receiver_decision true true true none).mpr (by decide)

theorem case_925_label_only : (
open CWE CWE.Android in ImproperIntentVerificationByBroadcastReceiver (observedReceiver true false true (some true)) () ()
) :=
(CWE.Android.receiver_decision true false true (some true)).mpr (by decide)

theorem case_925_fail_closed : (
open CWE CWE.Android in ¬ ImproperIntentVerificationByBroadcastReceiver (observedReceiver true true true (some false)) () ()
) :=
(not_congr (CWE.Android.receiver_decision true true true (some false))).mpr (by decide)

theorem case_925_not_received : (
open CWE CWE.Android in ¬ ImproperIntentVerificationByBroadcastReceiver (observedReceiver false false true (some true)) () ()
) :=
(not_congr (CWE.Android.receiver_decision false false true (some true))).mpr (by decide)

theorem case_925_verified : (
open CWE CWE.Android in ∀ {R N A P : Type} {m : Broadcast R N A P} {r a}, m.CheckedSource r a → ¬ ImproperIntentVerificationByBroadcastReceiver m r a
) :=
CWE.Android.sound_receiver

theorem case_925_system_rule : (
open CWE CWE.Android in ∀ {R N A P : Type} (m : ReservedAction R N A P) {r a}, m.broadcast.delivered r a → (m.address r).implicit = true → m.reserved r → m.broadcast.incoming.origin.validSource (m.broadcast.key r a) (m.broadcast.incoming.origin.source (m.broadcast.key r a))
) :=
CWE.Android.implicit_platform_origin

theorem case_925_explicit_not_implicit : (
open CWE CWE.Android in ∀ {A N : Type} (a : A) (n : N), (Address.component a n).implicit = false
) :=
fun _ _ => rfl

theorem case_925_to_940 : (
open CWE CWE.Android in ∀ {R N A P : Type} {m : Broadcast R N A P} {r a}, ImproperIntentVerificationByBroadcastReceiver m r a → m.incoming.establishedFor r (m.component r).name a → ImproperVerificationOfSourceOfCommunicationChannel m.incoming r (m.component r).name a
) :=
CWE.Android.receiver_to_940

theorem case_925_without_940 : (
open CWE CWE.Android in ∀ {R N A P : Type} {m : Broadcast R N A P} {r a}, ImproperIntentVerificationByBroadcastReceiver m r a → ¬ m.incoming.establishedFor r (m.component r).name a → ImproperIntentVerificationByBroadcastReceiver m r a ∧ ¬ ImproperVerificationOfSourceOfCommunicationChannel m.incoming r (m.component r).name a
) :=
CWE.Android.receiver_without_940

theorem case_927_occurrence : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ImplicitIntentForSensitiveCommunication m r ↔ m.sent r ∧ m.forOtherApps r ∧ (m.address r).implicit = true ∧ ∃ d, m.carries r d ∧ m.sensitive d
) :=
Iff.rfl

theorem case_927_explicit : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ∀ {a n}, m.address r = .component a n → ¬ ImplicitIntentForSensitiveCommunication m r
) :=
CWE.Android.explicit_target

theorem case_927_not_sent : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ¬ m.sent r → ¬ ImplicitIntentForSensitiveCommunication m r
) :=
CWE.Android.no_transmission

theorem case_927_scoped_implicit : (
open CWE CWE.Android in ∀ {A N : Type} (a : A), (Address.packageOnly a : Address A N).implicit = true
) :=
fun _ => rfl

theorem case_927_ordered : (
open CWE CWE.Android in ∀ {R A D U : Type} (m : Delivery R A D U) (r : R) (a : A) (e : OrderedEffect), m.OrderedImpact r a e ↔ m.kind r = .ordered ∧ m.received r a ∧ m.earlierThanAnotherReceiver r a ∧ m.effect r a e
) :=
fun _ _ _ _ => Iff.rfl

theorem case_927_sticky : (
open CWE CWE.Android in ∀ {R A D U : Type} (m : Delivery R A D U) (r : R) (a : A), m.LaterStickyReceipt r a ↔ m.kind r = .sticky ∧ m.retainedUntilRegistration r a ∧ m.received r a
) :=
fun _ _ _ => Iff.rfl

theorem case_927_uri : (
open CWE CWE.Android in ∀ {R N A D U : Type} (m : Delivery R A D U) (t : Transmission R N A D) (r : R) (a : A) (u : U) (mode : UriMode), m.SensitiveUriAccess t r a u mode ↔ m.received r a ∧ m.grantUsed r a u mode ∧ ¬ m.ordinaryAccess a u mode ∧ ∃ d, m.uriFor r u d ∧ t.carries r d ∧ t.sensitive d
) :=
fun _ _ _ _ _ _ => Iff.rfl

theorem case_927_to_923 : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ImplicitIntentForSensitiveCommunication m r → ∀ (e : EndpointRestriction R N A) (c : N), (m.sent r → e.established r c) → ((∃ d, m.carries r d ∧ m.sensitive d) → e.protectedOperation r c) → (∃ a, e.admits r c a ∧ ¬ e.intended r c a) → ImproperRestrictionOfChannelToIntendedEndpoints e r
) :=
CWE.Android.sensitive_to_923

theorem case_927_without_923 : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ImplicitIntentForSensitiveCommunication m r → ∀ e : EndpointRestriction R N A, (∀ c, e.established r c → e.protectedOperation r c → ∀ a, e.admits r c a → e.intended r c a) → ImplicitIntentForSensitiveCommunication m r ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints e r
) :=
CWE.Android.sensitive_without_923

theorem case_927_to_285 : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ImplicitIntentForSensitiveCommunication m r → ∀ z : Authorization (R × D), (∀ d, m.carries r d → m.sensitive d → z.Applies (r,d) ∧ z.check (r,d) = some true ∧ ¬ z.access.intended (r,d)) → ∃ d, m.carries r d ∧ m.sensitive d ∧ ImproperAuthorization z (r,d)
) :=
CWE.Android.sensitive_to_285

theorem case_927_without_285 : (
open CWE CWE.Android in ∀ {R N A D : Type} {m : Transmission R N A D} {r}, ImplicitIntentForSensitiveCommunication m r → ∀ z : Authorization (R × D), (∀ d, z.CheckCorrect (r,d)) → ImplicitIntentForSensitiveCommunication m r ∧ ∀ d, ¬ ImproperAuthorization z (r,d)
) :=
CWE.Android.sensitive_without_285

end VulnologyTests.Proofs.AndroidIntent
