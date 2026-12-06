import Vulnology.CWE.CommunicationOriginParents

namespace CWE

/-- Hold the notification and handling context fixed while varying its possible
sender. The deployment determines who may present it at the observed location;
the product and its control policy determine how that location is used. -/
structure EventLocationTrust (Event Location Sender : Type) where
  origin : OriginValidation (Event × Sender) Sender
  location : Event → Location
  mayPresent : Event → Location → Sender → Prop
  locationGrantsControl : Event → Location → Prop

def EventLocationTrust.exposed (m : EventLocationTrust E L S) (e : E) (s : S) : Prop :=
  m.mayPresent e (m.location e) s ∧ m.origin.source (e,s) = s ∧
  m.origin.validation.Applies (e,s) ∧ ¬ m.origin.validation.property (e,s) ∧
  ¬ Decision.Sound (m.origin.validation.property (e,s)) (m.origin.site.check (e,s))

def TrustOfSystemEventData (m : EventLocationTrust E L S) (e : E) : Prop :=
  m.locationGrantsControl e (m.location e) ∧ ∃ s, m.exposed e s

theorem EventLocationTrust.independent_sender_check (m : EventLocationTrust E L S) {e}
    (sound : ∀ s, m.mayPresent e (m.location e) s →
      Decision.Sound (m.origin.validation.property (e,s)) (m.origin.site.check (e,s))) :
    ¬ TrustOfSystemEventData m e := by
  rintro ⟨_,s,atLocation,_,_,_,missing⟩
  exact missing (sound s atLocation)

theorem EventLocationTrust.private_location (m : EventLocationTrust E L S) {e}
    (privateToSenders : ∀ s, m.mayPresent e (m.location e) s → m.origin.validation.property (e,s)) :
    ¬ TrustOfSystemEventData m e := by
  rintro ⟨_,s,atLocation,_,_,untrusted,_⟩
  exact untrusted (privateToSenders s atLocation)

theorem EventLocationTrust.invalid_intake (m : EventLocationTrust E L S) {e}
    (valid accepts rejected : E × S → Prop) (weak : TrustOfSystemEventData m e)
    (materialized : ∃ s, m.exposed e s ∧ (m.locationGrantsControl e (m.location e) → accepts (e,s)) ∧
      ¬ valid (e,s) ∧ rejected (e,s)) :
    ∃ s, InsufficientVerificationOfDataAuthenticity (m.origin.authenticity valid accepts rejected) (e,s) := by
  obtain ⟨s,exposure,acceptsGrant,invalid,rejects⟩ := materialized
  obtain ⟨_,_,applies,_,unsound⟩ := exposure
  exact ⟨s, origin_causes_invalid_intake ⟨applies,fun correct => unsound (Decision.correct_implies_sound correct)⟩
    (acceptsGrant weak.1) invalid rejects⟩

/-- A shared event location can undermine a control decision while every
actual intake contains genuine data. The potential sender need not act. -/
theorem EventLocationTrust.genuine_notifications :
    ∃ m : EventLocationTrust Unit Unit Bool, TrustOfSystemEventData m () ∧
      ∀ s, ¬ InsufficientVerificationOfDataAuthenticity
        (m.origin.authenticity (fun _ => True) (fun _ => True) (fun _ => False)) ((),s) := by
  let m : EventLocationTrust Unit Unit Bool :=
    ⟨⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, Prod.snd, fun _ s => s = true⟩,
      id, fun _ _ _ => True, fun _ _ => True⟩
  refine ⟨m, ⟨trivial,false,trivial,rfl,⟨trivial,trivial,trivial⟩,Bool.noConfusion,?_⟩,
    fun _ => DataAuthenticity.valid_receipt trivial⟩
  rintro ⟨_,impossible,_⟩
  cases impossible

end CWE
