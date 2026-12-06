import Vulnology.CWE.DataProtectionCWE319

namespace CWE

/-- CWE-522: susceptible unauthorized interception/retrieval of the same
credential, including encrypted carriers whose protection can be defeated. -/
abbrev InsufficientlyProtectedCredentials
    (m : CredentialProtection Occurrence Information Carrier Resource Channel Actor) (occurrence : Occurrence) : Prop :=
  m.authenticationCredential (m.disclosure.handling.information occurrence) ∧
    ∃ carrier location actor, m.disclosure.handling.Present occurrence carrier location ∧
      ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) ∧
      m.disclosure.canObserve actor location carrier ∧
      m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence)

theorem noUnauthorizedRecovery_excludes_insufficientCredentialProtection
    {m : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (secure : ∀ carrier location actor, m.disclosure.handling.Present occurrence carrier location →
      m.disclosure.canObserve actor location carrier → m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) →
      m.disclosure.authorized actor (m.disclosure.handling.information occurrence)) :
    ¬ InsufficientlyProtectedCredentials m occurrence := by
  rintro ⟨_, carrier, location, actor, present, unauthorized, observes, recovers⟩
  exact unauthorized (secure carrier location actor present observes recovers)


end CWE
