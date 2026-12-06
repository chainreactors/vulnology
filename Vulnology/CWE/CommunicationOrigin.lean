import Vulnology.CWE.ValidationSite

namespace CWE

/-- The origin of this receipt is the source of the data or communication. Its
identity and the applicable origin policy are independent of the product's check. -/
structure OriginValidation (Receipt Peer : Type) where
  site : ValidationSite Receipt
  source : Receipt → Peer
  validSource : Receipt → Peer → Prop

def OriginValidation.validation (m : OriginValidation R P) : InputValidation R :=
  ⟨m.site, fun r => m.validSource r (m.source r)⟩

def OriginValidationError (m : OriginValidation R P) (r : R) : Prop :=
  m.validation.Applies r ∧ ¬ m.validation.Correct r

theorem OriginValidation.invalid_of_accepted_error {m : OriginValidation R P} {r}
    (h : OriginValidationError m r) (accepted : m.site.check r = some true) : ¬ m.validSource r (m.source r) :=
  fun valid => h.2 ⟨true, accepted, ⟨fun _ => valid, fun _ => rfl⟩⟩

/-- A request occurrence fixes the channel, the initiating actor and its actual
transport source. The initiator need not be an authenticated application user. -/
structure IncomingChannel (Receipt Channel Initiator Peer : Type) where
  establishedFor : Receipt → Channel → Initiator → Prop
  origin : OriginValidation (Receipt × Channel × Initiator) Peer

def ImproperVerificationOfSourceOfCommunicationChannel (m : IncomingChannel R C A P)
    (r : R) (c : C) (a : A) : Prop :=
  m.establishedFor r c a ∧ OriginValidationError m.origin (r,c,a)

/-- A specification can denote a single address, a set, or an absent selection.
The destination is independently specified for the request's intended actor. -/
structure OutgoingChannel (Receipt Channel Actor Specification : Type) where
  createdFor : Receipt → Channel → Actor → Prop
  specified : Receipt → Channel → Actor → Specification
  correct : Receipt → Actor → Specification → Prop

def IncorrectlySpecifiedDestinationInCommunicationChannel (m : OutgoingChannel R C A S)
    (r : R) (c : C) (a : A) : Prop :=
  m.createdFor r c a ∧ ¬ m.correct r a (m.specified r c a)

theorem incoming_implies_origin {m : IncomingChannel R C A P} {r c a}
    (h : ImproperVerificationOfSourceOfCommunicationChannel m r c a) :
    OriginValidationError m.origin (r,c,a) := h.2

theorem origin_without_incoming : ∃ m : IncomingChannel Unit Unit Unit Unit,
    OriginValidationError m.origin ((),(),()) ∧ ¬ ImproperVerificationOfSourceOfCommunicationChannel m () () () := by
  let m : IncomingChannel Unit Unit Unit Unit := ⟨fun _ _ _ => False,
    ⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => none⟩, fun _ => (), fun _ _ => True⟩⟩
  exact ⟨m, ⟨⟨trivial,trivial,trivial⟩, Decision.absent_not_correct _⟩, fun h => h.1⟩

/-- A trusted constant can be wrong. A caller-supplied choice can also include
an unintended destination. Both are evaluated against the same actor's policy. -/
theorem incorrect_constant_and_supplied :
    ∃ fixed supplied : OutgoingChannel Bool Unit Unit Bool,
      (∀ input, IncorrectlySpecifiedDestinationInCommunicationChannel fixed input () ()) ∧
      IncorrectlySpecifiedDestinationInCommunicationChannel supplied true () () ∧
      ¬ IncorrectlySpecifiedDestinationInCommunicationChannel supplied false () () := by
  let make := fun (select : Bool → Bool) => (⟨fun _ _ _ => True, fun i _ _ => select i,
    fun _ _ actual => actual = false⟩ : OutgoingChannel Bool Unit Unit Bool)
  exact ⟨make (fun _ => true), make id, fun _ => ⟨trivial, Bool.noConfusion⟩,
    ⟨trivial, Bool.noConfusion⟩, fun h => h.2 rfl⟩

end CWE
