import Vulnology.CWE.AndroidComponents
import Vulnology.CWE.CommunicationOriginParents

namespace CWE.Android

/-- Android calls a message implicit when its exact component is unspecified.
A package constraint may still restrict eligible receivers to one application. -/
inductive Address (App Name : Type) where
  | component (app : App) (name : Name)
  | packageOnly (app : App)
  | unspecified
  deriving DecidableEq, Repr

def Address.implicit : Address App Name → Bool
  | .component _ _ => false
  | .packageOnly _ | .unspecified => true

structure Broadcast (Receipt Name App Peer : Type) where
  incoming : IncomingChannel Receipt Name App Peer
  component : Receipt → Component Name App
  delivered : Receipt → App → Prop

variable {R N A P D U : Type}

abbrev Broadcast.key (m : Broadcast R N A P) (r : R) (sender : A) := (r,(m.component r).name,sender)

abbrev Broadcast.CheckedSource (m : Broadcast R N A P) (r : R) (sender : A) : Prop :=
  let k := m.key r sender
  Decision.Sound (m.incoming.origin.validSource k (m.incoming.origin.source k)) (m.incoming.origin.site.check k)

abbrev _root_.CWE.ImproperIntentVerificationByBroadcastReceiver (m : Broadcast R N A P) (r : R) (source : A) : Prop :=
  (m.component r).kind = .receiver ∧ m.delivered r source ∧
    m.incoming.origin.validation.Applies (m.key r source) ∧ ¬ m.CheckedSource r source

theorem receiver_to_940 {m : Broadcast R N A P} {r source}
    (bad : ImproperIntentVerificationByBroadcastReceiver m r source)
    (channel : m.incoming.establishedFor r (m.component r).name source) :
    ImproperVerificationOfSourceOfCommunicationChannel m.incoming r (m.component r).name source :=
  ⟨channel, bad.2.2.1, fun correct => bad.2.2.2 (Decision.correct_implies_sound correct)⟩

theorem receiver_without_940 {m : Broadcast R N A P} {r source}
    (bad : ImproperIntentVerificationByBroadcastReceiver m r source)
    (unestablished : ¬ m.incoming.establishedFor r (m.component r).name source) :
    ImproperIntentVerificationByBroadcastReceiver m r source ∧
      ¬ ImproperVerificationOfSourceOfCommunicationChannel m.incoming r (m.component r).name source :=
  ⟨bad, fun h => unestablished h.1⟩

theorem sound_receiver {m : Broadcast R N A P} {r source} (sound : m.CheckedSource r source) :
    ¬ ImproperIntentVerificationByBroadcastReceiver m r source := fun h => h.2.2.2 sound

/-- A closed observation of a received action distinguishes a reviewed origin
from a check performed only on an intent label. -/
def observedReceiver (received permitted connected : Bool) (checked : Option Bool) : Broadcast Unit Unit Unit Unit where
  incoming := ⟨fun _ _ _ => connected = true, ⟨⟨fun _ => True, fun _ => received = true,
    fun _ => True, fun _ => checked⟩, fun _ => (), fun _ _ => permitted = true⟩⟩
  component _ := ⟨(),(),.receiver⟩
  delivered _ _ := received = true

theorem receiver_decision (received permitted connected : Bool) (checked : Option Bool) :
    ImproperIntentVerificationByBroadcastReceiver (observedReceiver received permitted connected checked) () () ↔
      received = true ∧ (checked = none ∨ checked = some true ∧ permitted = false) := by
  change (_ ∧ _ ∧ _ ∧ ¬ Decision.Sound (permitted = true) checked) ↔ _
  rw [Decision.unsound_iff_absent_or_false_acceptance]
  cases received <;> cases permitted <;> rcases checked with _ | (_ | _) <;>
    simp [observedReceiver, InputValidation.Applies, OriginValidation.validation]

/-- A reviewed platform rule about implicit deliveries has an address premise.
Matching a receiver filter alone supplies no evidence about a particular source. -/
structure ReservedAction (Receipt Name App Peer : Type) where
  broadcast : Broadcast Receipt Name App Peer
  address : Receipt → Address App Name
  reserved : Receipt → Prop
  platformRule : ∀ r sender, broadcast.delivered r sender → (address r).implicit = true → reserved r →
    broadcast.incoming.origin.validSource (broadcast.key r sender) (broadcast.incoming.origin.source (broadcast.key r sender))

theorem implicit_platform_origin (m : ReservedAction R N A P) {r sender} (delivered : m.broadcast.delivered r sender)
    (implicitRoute : (m.address r).implicit = true) (reserved : m.reserved r) :
    m.broadcast.incoming.origin.validSource (m.broadcast.key r sender)
      (m.broadcast.incoming.origin.source (m.broadcast.key r sender)) :=
  m.platformRule r sender delivered implicitRoute reserved

/-- The send occurrence identifies the same message and its payload. Registration
or constructing a candidate intent does not establish an Android transmission. -/
structure Transmission (Occurrence Name App Data : Type) where
  sent : Occurrence → Prop
  forOtherApps : Occurrence → Prop
  address : Occurrence → Address App Name
  carries : Occurrence → Data → Prop
  sensitive : Data → Prop

abbrev _root_.CWE.ImplicitIntentForSensitiveCommunication (m : Transmission R N A D) (r : R) : Prop :=
  m.sent r ∧ m.forOtherApps r ∧ (m.address r).implicit = true ∧ ∃ data, m.carries r data ∧ m.sensitive data

theorem explicit_target {m : Transmission R N A D} {r app name} (exactTarget : m.address r = .component app name) :
    ¬ ImplicitIntentForSensitiveCommunication m r := by
  intro bad
  have implicitTarget := bad.2.2.1
  rw [exactTarget] at implicitTarget
  cases implicitTarget

theorem no_transmission {m : Transmission R N A D} {r} (notSent : ¬ m.sent r) :
    ¬ ImplicitIntentForSensitiveCommunication m r := fun bad => notSent bad.1

theorem sensitive_to_923 {m : Transmission R N A D} {r} (bad : ImplicitIntentForSensitiveCommunication m r)
    (e : EndpointRestriction R N A) (route : N)
    (establishes : m.sent r → e.established r route)
    (requiresProtection : (∃ d, m.carries r d ∧ m.sensitive d) → e.protectedOperation r route)
    (unintended : ∃ peer, e.admits r route peer ∧ ¬ e.intended r route peer) :
    ImproperRestrictionOfChannelToIntendedEndpoints e r :=
  ⟨route, establishes bad.1, requiresProtection bad.2.2.2, unintended⟩

theorem sensitive_without_923 {m : Transmission R N A D} {r} (bad : ImplicitIntentForSensitiveCommunication m r)
    (e : EndpointRestriction R N A)
    (contained : ∀ c, e.established r c → e.protectedOperation r c → ∀ a, e.admits r c a → e.intended r c a) :
    ImplicitIntentForSensitiveCommunication m r ∧ ¬ ImproperRestrictionOfChannelToIntendedEndpoints e r :=
  ⟨bad, contained_peers_exclude_923 contained⟩

theorem sensitive_to_285 {m : Transmission R N A D} {r} (bad : ImplicitIntentForSensitiveCommunication m r)
    (z : Authorization (R × D)) (forData : ∀ d, m.carries r d → m.sensitive d →
      z.Applies (r,d) ∧ z.check (r,d) = some true ∧ ¬ z.access.intended (r,d)) :
    ∃ d, m.carries r d ∧ m.sensitive d ∧ ImproperAuthorization z (r,d) := by
  obtain ⟨d, carried, sensitive⟩ := bad.2.2.2
  obtain ⟨applies, accepted, denied⟩ := forData d carried sensitive
  refine ⟨d, carried, sensitive, applies, ?_⟩
  rintro ⟨decision, atGate, approved⟩
  rw [accepted] at atGate
  cases Option.some.inj atGate
  exact denied (approved.mp rfl)

theorem sensitive_without_285 {m : Transmission R N A D} {r} (bad : ImplicitIntentForSensitiveCommunication m r)
    (z : Authorization (R × D)) (correct : ∀ d, z.CheckCorrect (r,d)) :
    ImplicitIntentForSensitiveCommunication m r ∧ ∀ d, ¬ ImproperAuthorization z (r,d) :=
  ⟨bad, fun d => correctAuthorization_excludes_improperAuthorization (correct d)⟩

inductive DeliveryKind where | ordinary | ordered | sticky deriving DecidableEq, Repr
inductive OrderedEffect where | stoppedPropagation | alteredDownstreamData deriving DecidableEq, Repr
inductive UriMode where | read | write deriving DecidableEq, Repr

/-- Catalogue consequences need actual receiver-specific observations. The
existence of an implicit message does not establish interception or impact. -/
structure Delivery (Occurrence App Data Uri : Type) where
  kind : Occurrence → DeliveryKind
  received : Occurrence → App → Prop
  earlierThanAnotherReceiver : Occurrence → App → Prop
  effect : Occurrence → App → OrderedEffect → Prop
  retainedUntilRegistration : Occurrence → App → Prop
  uriFor : Occurrence → Uri → Data → Prop
  grantUsed : Occurrence → App → Uri → UriMode → Prop
  ordinaryAccess : App → Uri → UriMode → Prop

abbrev Delivery.OrderedImpact (m : Delivery R A D U) (r : R) (a : A) (effect : OrderedEffect) : Prop :=
  m.kind r = .ordered ∧ m.received r a ∧ m.earlierThanAnotherReceiver r a ∧ m.effect r a effect

abbrev Delivery.LaterStickyReceipt (m : Delivery R A D U) (r : R) (a : A) : Prop :=
  m.kind r = .sticky ∧ m.retainedUntilRegistration r a ∧ m.received r a

abbrev Delivery.SensitiveUriAccess (m : Delivery R A D U) (t : Transmission R N A D) (r : R) (a : A) (u : U) (mode : UriMode) : Prop :=
  m.received r a ∧ m.grantUsed r a u mode ∧ ¬ m.ordinaryAccess a u mode ∧ ∃ d, m.uriFor r u d ∧ t.carries r d ∧ t.sensitive d

end CWE.Android
