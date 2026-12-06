import Vulnology.CWE.MessageIntegrity
import Vulnology.CWE.RecordIntegritySource

namespace CWE.RecordIntegrity

/-- The receipt covers one complete, source-pinned application protocol. Its
only possible mechanism is the check-value field in the approved frame grammar. -/
abbrev Observation.protocol (o : Observation) : TransmissionIntegrity Unit Unit Unit where
  inScope := fun _ => True
  uses := fun _ _ => True
  verifiesInTransit := fun _ _ => o.field.isSome = true

theorem support_iff (o : Observation) :
    MissingIntegrityCheckSupport o.protocol () ↔ o.field = none := by
  cases h : o.field <;> simp [MissingIntegrityCheckSupport, Observation.protocol, h]

/-- Each value decision belongs to a particular received message. The two
occurrences can share a field while disagreeing on whether it is valid. -/
def Observation.delivery (o : Observation) (substituted : Bool) : Delivery :=
  if substituted then o.alternate else o.original

abbrev Observation.receiver (o : Observation) : InputValidation (Bool × Nat × Nat) where
  site := {
    inScope := fun _ => True
    received := fun (a, m, v) => m = (o.delivery a).reading ∧ o.field = some v
    mustValidate := fun _ => o.requiresValueCheck = true
    check := fun (a, _, _) => (o.delivery a).decision }
  property := fun (_, m, v) => crc32 m = v

theorem value_failure_iff (o : Observation) (a : Bool) :
    ImproperIntegrityCheckValueValidation o.receiver a ↔
      o.requiresValueCheck = true ∧ o.field.any (fun v =>
        (o.delivery a).decision != some (decide (crc32 (o.delivery a).reading = v))) = true := by
  have atDelivery : ImproperIntegrityCheckValueValidation o.receiver a ↔
      ∃ v, o.field = some v ∧ o.requiresValueCheck = true ∧
        ¬ Decision.Correct (crc32 (o.delivery a).reading = v) (o.delivery a).decision := by
    constructor
    · rintro ⟨m, v, ⟨_, ⟨rfl, field⟩, required⟩, failure⟩
      exact ⟨v, field, required, failure⟩
    · rintro ⟨v, field, required, failure⟩
      exact ⟨(o.delivery a).reading, v, ⟨trivial, ⟨rfl, field⟩, required⟩, failure⟩
  rw [atDelivery]
  cases field : o.field with
  | none => simp
  | some v =>
    cases decision : (o.delivery a).decision with
    | none => simp [Decision.Correct]
    | some b =>
      cases b <;> by_cases valid : crc32 (o.delivery a).reading = v <;>
        simp [Decision.Correct, Decision.Agrees, valid]

abbrev Observation.channel (o : Observation) : ChannelIntegrity Unit Unit Unit Nat Bool where
  inScope := fun _ => True
  established := fun _ _ _ => True
  received := fun _ _ _ m => m = o.original.reading
  possible := fun _ _ _ _ _ => True
  admitted := fun _ _ _ _ a => (o.delivery a).delivered = some (o.delivery a).reading
  unmodified := fun _ _ _ m a => (o.delivery a).reading = m

theorem channel_iff (o : Observation) :
    InsufficientChannelMessageIntegrity o.channel () ↔
      o.alternate.delivered = some o.alternate.reading ∧ o.alternate.reading ≠ o.original.reading := by
  constructor
  · rintro ⟨_, _, _, _, _, rfl, a, _, admitted, different⟩
    cases a with
    | false => exact False.elim (different rfl)
    | true => exact ⟨admitted, different⟩
  · rintro ⟨admitted, different⟩
    exact ⟨trivial, (), (), o.original.reading, trivial, rfl, true, trivial, admitted, different⟩

end CWE.RecordIntegrity
