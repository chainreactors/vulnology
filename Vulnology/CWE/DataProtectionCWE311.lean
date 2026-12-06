import Vulnology.CWE.DataProtection

namespace CWE

/-- CWE-311: actual sensitive/critical information, not encrypted before the
actual storage/transmission boundary. Exploitability is not a premise. -/
abbrev MissingEncryptionOfSensitiveData
    (m : DataHandling Occurrence Information Carrier Resource Channel) (occurrence : Occurrence) : Prop :=
  ∃ carrier location, m.Present occurrence carrier location ∧ m.Relevant occurrence ∧
    ¬ m.encryptedBefore occurrence carrier location (m.information occurrence)

theorem encryptedActualData_excludes_missingEncryption
    {m : DataHandling Occurrence Information Carrier Resource Channel} {occurrence}
    (encrypted : ∀ carrier location, m.Present occurrence carrier location → m.Relevant occurrence →
      m.encryptedBefore occurrence carrier location (m.information occurrence)) :
    ¬ MissingEncryptionOfSensitiveData m occurrence := by
  rintro ⟨carrier, location, present, relevant, missing⟩
  exact missing (encrypted carrier location present relevant)


end CWE
