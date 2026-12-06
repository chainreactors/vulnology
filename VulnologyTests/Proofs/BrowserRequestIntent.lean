import Vulnology.CWE.BrowserRequestIntent

namespace VulnologyTests.Proofs.BrowserRequestIntent

theorem case_352_simultaneous : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}, CrossSiteRequestForgery m c r ↔ m.failure r ∧ c.present m r
) :=
Iff.rfl

theorem case_352_intent_decision : (
open CWE CWE.BrowserRequest in ∀ (web intended possible : Bool) (check : Option Bool), (intentObservation web intended possible check).failure () ↔ web ∧ possible ∧ (check = none ∨ check = some true ∧ intended = false)
) :=
CWE.BrowserRequest.intent_observation_iff

theorem case_352_missing_intent : (
open CWE CWE.BrowserRequest in (intentObservation true true true none).failure ()
) :=
(CWE.BrowserRequest.intent_observation_iff true true true none).mpr (by decide)

theorem case_352_identity_alone : (
open CWE CWE.BrowserRequest in (intentObservation true false true (some true)).failure ()
) :=
(CWE.BrowserRequest.intent_observation_iff true false true (some true)).mpr (by decide)

theorem case_352_intent_verified : (
open CWE CWE.BrowserRequest in ¬ (intentObservation true true true (some true)).failure ()
) :=
(not_congr (CWE.BrowserRequest.intent_observation_iff true true true (some true))).mpr (by decide)

theorem case_352_refused : (
open CWE CWE.BrowserRequest in ¬ (intentObservation true false true (some false)).failure ()
) :=
(not_congr (CWE.BrowserRequest.intent_observation_iff true false true (some false))).mpr (by decide)

theorem case_352_conservative_refusal : (
open CWE CWE.BrowserRequest in ¬ (intentObservation true true true (some false)).failure ()
) :=
(not_congr (CWE.BrowserRequest.intent_observation_iff true true true (some false))).mpr (by decide)

theorem case_352_authorized_only : (
open CWE CWE.BrowserRequest in ¬ (intentObservation true false false none).failure ()
) :=
(not_congr (CWE.BrowserRequest.intent_observation_iff true false false none)).mpr (by decide)

theorem case_352_not_web : (
open CWE CWE.BrowserRequest in ¬ (intentObservation false false true none).failure ()
) :=
(not_congr (CWE.BrowserRequest.intent_observation_iff false false true none)).mpr (by decide)

theorem case_352_requires : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}, CrossSiteRequestForgery m c r → OriginValidationError c.origin r ∧ UnintendedProxyOrIntermediary c.relay r ∧ ExternalControlOfCriticalStateData c.state r ∧ ∃ record, c.legacy613 r = some record ∧ c.supports613 r record
) :=
CWE.BrowserRequest.requires_components

theorem case_352_aligned_handoff : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}, c.handoff m r → UnintendedProxyOrIntermediary c.relay r
) :=
CWE.BrowserRequest.Components.handoff_to_441

theorem case_352_historical_unestablished : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} (m : Intent R U O A) {c : Components R U O A} {r : R}, c.legacy613 r = none → ¬ CrossSiteRequestForgery m c r
) :=
CWE.BrowserRequest.missing_legacy

theorem case_352_to_345 : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}, CrossSiteRequestForgery m c r → ∀ accepted valid adequate : R → Prop, accepted r → ¬ valid r → adequate r → InsufficientVerificationOfDataAuthenticity (c.origin.authenticity valid accepted adequate) r
) :=
CWE.BrowserRequest.to_345

theorem case_352_without_345 : (
open CWE CWE.BrowserRequest in ∀ {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}, CrossSiteRequestForgery m c r → CrossSiteRequestForgery m c r ∧ ¬ InsufficientVerificationOfDataAuthenticity (c.origin.authenticity (fun _ => True) (fun _ => True) (fun _ => True)) r
) :=
CWE.BrowserRequest.genuine_without_345

end VulnologyTests.Proofs.BrowserRequestIntent
