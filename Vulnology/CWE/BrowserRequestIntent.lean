import Vulnology.CWE.CommunicationOriginParents
import Vulnology.CWE.IntermediaryOrigin
import Vulnology.CWE.CriticalStateLocation

namespace CWE.BrowserRequest

/-- The sender and operation are bound to the same web request. An actor's
capability to initiate a request is distinct from the sender's intent. -/
structure Intent (Receipt User Operation Initiator : Type) where
  web : Receipt → Prop
  site : ValidationSite Receipt
  sender : Receipt → User
  action : Receipt → Operation
  intended : Receipt → User → Operation → Prop
  initiation : AccessControl (Receipt × Initiator)

def Intent.validation {R U O A : Type} (m : Intent R U O A) : InputValidation R :=
  ⟨m.site, fun r => m.intended r (m.sender r) (m.action r)⟩

def Intent.failure {R U O A : Type} (m : Intent R U O A) (r : R) : Prop :=
  m.web r ∧ m.validation.Applies r ∧ (∃ actor, UnauthorizedAccess m.initiation (r, actor)) ∧
    ¬ Decision.Sound (m.validation.property r) (m.site.check r)

theorem Intent.sound {R U O A : Type} {m : Intent R U O A} {r : R}
    (guard : Decision.Sound (m.validation.property r) (m.site.check r)) : ¬ m.failure r :=
  fun bad => bad.2.2.2 guard

/-- Each type comes from its own component. A legacy review names the record
on which attribution was based; absence is not evidence about session expiry. -/
structure Components (Receipt User Operation Initiator : Type) where
  Peer : Type
  origin : OriginValidation Receipt Peer
  attributed : Receipt → Peer → Initiator → Prop
  intermediaryUser : Receipt → User
  Recipient : Type
  relay : Intermediary Receipt Initiator Operation Recipient
  State : Type
  Location : Type
  Actor : Type
  Access : Type
  state : StoredState Receipt State Location Actor Access
  Record : Type
  legacy613 : Receipt → Option Record
  supports613 : Receipt → Record → Prop

def Components.handoff {R U O A : Type} (c : Components R U O A) (m : Intent R U O A) (r : R) : Prop :=
  c.intermediaryUser r = m.sender r ∧ ∃ actor recipient,
    UnauthorizedAccess m.initiation (r, actor) ∧ c.attributed r (c.origin.source r) actor ∧
    c.relay.received r actor (m.action r) ∧ c.relay.forwarded r (m.action r) recipient ∧
    c.relay.outside r recipient ∧ ¬ c.relay.preserves r actor (m.action r) recipient

theorem Components.handoff_to_441 {R U O A : Type} {c : Components R U O A} {m : Intent R U O A} {r : R}
    (same : c.handoff m r) : UnintendedProxyOrIntermediary c.relay r := by
  obtain ⟨_, actor, recipient, _, _, received, forwarded, outside, lost⟩ := same
  exact ⟨actor, m.action r, recipient, received, forwarded, outside, lost⟩

def Components.present {R U O A : Type} (c : Components R U O A) (m : Intent R U O A) (r : R) : Prop :=
  OriginValidationError c.origin r ∧ c.handoff m r ∧ ExternalControlOfCriticalStateData c.state r ∧
    ∃ record, c.legacy613 r = some record ∧ c.supports613 r record

end CWE.BrowserRequest
namespace CWE

def CrossSiteRequestForgery {R U O A : Type} (m : BrowserRequest.Intent R U O A)
    (c : BrowserRequest.Components R U O A) (r : R) : Prop := m.failure r ∧ c.present m r

namespace BrowserRequest

theorem to_345 {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}
    (bad : CrossSiteRequestForgery m c r) (accepted valid adequate : R → Prop)
    (intake : accepted r) (wrong : ¬ valid r) (caused : adequate r) :
    InsufficientVerificationOfDataAuthenticity (c.origin.authenticity valid accepted adequate) r :=
  origin_causes_invalid_intake bad.2.1 intake wrong caused

theorem genuine_without_345 {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}
    (bad : CrossSiteRequestForgery m c r) : CrossSiteRequestForgery m c r ∧
      ¬ InsufficientVerificationOfDataAuthenticity
        (c.origin.authenticity (fun _ => True) (fun _ => True) (fun _ => True)) r :=
  ⟨bad, DataAuthenticity.valid_receipt trivial⟩

theorem requires_components {R U O A : Type} {m : Intent R U O A} {c : Components R U O A} {r : R}
    (bad : CrossSiteRequestForgery m c r) : OriginValidationError c.origin r ∧
    UnintendedProxyOrIntermediary c.relay r ∧ ExternalControlOfCriticalStateData c.state r ∧
    ∃ record, c.legacy613 r = some record ∧ c.supports613 r record :=
  ⟨bad.2.1, Components.handoff_to_441 bad.2.2.1, bad.2.2.2⟩

theorem sound_intent {R U O A : Type} {m : Intent R U O A} (c : Components R U O A) {r : R}
    (sound : Decision.Sound (m.validation.property r) (m.site.check r)) : ¬ CrossSiteRequestForgery m c r :=
  fun bad => m.sound sound bad.1

theorem missing_legacy {R U O A : Type} (m : Intent R U O A) {c : Components R U O A} {r : R}
    (missing : c.legacy613 r = none) : ¬ CrossSiteRequestForgery m c r := by
  rintro ⟨_, _, _, _, record, present, _⟩
  rw [missing] at present
  contradiction

def intentObservation (web intended outside : Bool) (decision : Option Bool) : Intent Unit Unit Unit Unit :=
  ⟨fun _ => web, ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => decision⟩,
   fun _ => (), fun _ => (), fun _ _ _ => intended,
   ⟨fun _ => True, fun _ => False, fun _ => outside, fun _ => outside⟩⟩

theorem intent_observation_iff (web intended outside : Bool) (check : Option Bool) :
    (intentObservation web intended outside check).failure () ↔
      web ∧ outside ∧ (check = none ∨ (check = some true ∧ intended = false)) := by
  rw [Intent.failure, Decision.unsound_iff_absent_or_false_acceptance]
  cases web <;> cases intended <;> cases outside <;> simp [intentObservation,
    Intent.validation, InputValidation.Applies, UnauthorizedAccess]

end BrowserRequest
end CWE
