import Vulnology.CWE.DataProtectionCWE312

namespace CWE

/-- CWE-319: unauthorized sniffability of this clear carrier on this actual
channel. There is no premise that an interception already succeeded. -/
abbrev CleartextTransmissionOfSensitiveData
    (m : DataDisclosure Occurrence Information Carrier Resource Channel Actor) (occurrence : Occurrence) : Prop :=
  ∃ carrier channel actor, m.handling.Present occurrence carrier (.transmitted channel) ∧
    m.handling.Relevant occurrence ∧ m.handling.cleartext carrier (m.handling.information occurrence) ∧
    m.canObserve actor (.transmitted channel) carrier ∧ ¬ m.authorized actor (m.handling.information occurrence)

theorem cleartextTransmission_implies_missingEncryption
    {m : DataDisclosure Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (clear : CleartextTransmissionOfSensitiveData m occurrence) :
    MissingEncryptionOfSensitiveData m.handling occurrence := by
  rcases clear with ⟨carrier, channel, _, present, relevant, cleartext, _⟩
  exact ⟨carrier, .transmitted channel, present, relevant,
    m.handling.cleartext_not_encrypted _ _ _ _ cleartext⟩


end CWE
