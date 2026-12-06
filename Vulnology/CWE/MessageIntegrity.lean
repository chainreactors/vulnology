import Vulnology.CWE.ValidationSite

namespace CWE

/-- An inventory for the selected protocol layer. The source adapter must
justify completeness before an empty mechanism relation can establish absence. -/
structure TransmissionIntegrity (Occurrence Protocol Mechanism : Type) where
  inScope : Occurrence → Prop
  uses : Occurrence → Protocol → Prop
  verifiesInTransit : Protocol → Mechanism → Prop

/-- CWE-353. Protocol support is independent of any one receiver's use of it. -/
def MissingIntegrityCheckSupport (m : TransmissionIntegrity E P K) (e : E) : Prop :=
  m.inScope e ∧ ∃ p, m.uses e p ∧ ¬ ∃ k, m.verifiesInTransit p k

def TransmissionIntegrity.forMessage {Part Check : Type}
    (carried : Part → Prop) (implemented : Check → Prop) (covers : Check → Part → Prop) :
    TransmissionIntegrity Unit Unit Check where
  inScope _ := True
  uses _ _ := True
  verifiesInTransit _ check := implemented check ∧ ∀ part, carried part → covers check part

theorem TransmissionIntegrity.missing_message_check_iff {P K : Type}
    (carried : P → Prop) (implemented : K → Prop) (covers : K → P → Prop) :
    MissingIntegrityCheckSupport (forMessage carried implemented covers) () ↔
      ∀ check, implemented check → ∃ part, carried part ∧ ¬ covers check part := by
  classical
  simp [MissingIntegrityCheckSupport, forMessage]

/-- CWE-354. The required check concerns this message and its integrity value
at this occurrence. The site owns receipt and applicability, and its property
supplies the independent validity criterion for this pair. -/
def ImproperIntegrityCheckValueValidation {E M V : Type}
    (v : InputValidation (E × M × V)) (e : E) : Prop :=
  ∃ message value, v.Applies (e, message, value) ∧ ¬ v.Correct (e, message, value)

theorem integrityValue_failure_iff_missing_or_wrong {E M V : Type}
    (v : InputValidation (E × M × V)) (e : E) :
    ImproperIntegrityCheckValueValidation v e ↔ ∃ m c, v.Applies (e, m, c) ∧
      (v.site.check (e, m, c) = none ∨ ∃ b, v.site.check (e, m, c) = some b ∧
        ¬ Decision.Agrees (v.property (e, m, c)) b) := by
  simp only [ImproperIntegrityCheckValueValidation, InputValidation.Correct, Decision.incorrect_iff_absent_or_wrong]

/-- An actual endpoint reception fixes the message and channel. The assurance
requirement ranges over the delivery alternatives admitted by that context's
threat or fault model. Each alternative has an independent integrity criterion
and a receiver disposition, including any protection below the application. -/
structure ChannelIntegrity (Occurrence Channel Endpoint Message Alternative : Type) where
  inScope : Occurrence → Prop
  established : Occurrence → Channel → Endpoint → Prop
  received : Occurrence → Channel → Endpoint → Message → Prop
  possible : Occurrence → Channel → Endpoint → Message → Alternative → Prop
  admitted : Occurrence → Channel → Endpoint → Message → Alternative → Prop
  unmodified : Occurrence → Channel → Endpoint → Message → Alternative → Prop

/-- CWE-924. An unchanged sample can travel over a channel with insufficient
integrity enforcement. A violating alternative is bound to the same reception. -/
def InsufficientChannelMessageIntegrity {E C P M A : Type}
    (m : ChannelIntegrity E C P M A) (e : E) : Prop :=
  m.inScope e ∧ ∃ c p msg, m.established e c p ∧ m.received e c p msg ∧
    ∃ a, m.possible e c p msg a ∧ m.admitted e c p msg a ∧ ¬ m.unmodified e c p msg a

theorem protected_deliveries_exclude_channel_failure {E C P M A : Type}
    {m : ChannelIntegrity E C P M A} {e : E}
    (protects : ∀ c p msg, m.established e c p → m.received e c p msg →
      ∀ a, m.possible e c p msg a → m.admitted e c p msg a → m.unmodified e c p msg a) :
    ¬ InsufficientChannelMessageIntegrity m e := by
  rintro ⟨_, c, p, msg, channel, received, a, possible, admitted, modified⟩
  exact modified (protects c p msg channel received a possible admitted)

end CWE
