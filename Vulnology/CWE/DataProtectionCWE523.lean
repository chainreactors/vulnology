import Vulnology.CWE.DataProtectionCWE522

namespace CWE

/-- CWE-523: inadequate protection of either login username or password in
this actual client-to-server transfer. Adequacy is an approved requirement;
it is not inferred from a TLS/cipher label or an absent attack observation. -/
abbrev UnprotectedLoginCredentials
    (m : LoginProtection Occurrence Information Carrier Resource Channel Endpoint) (occurrence : Occurrence) : Prop :=
  ∃ carrier channel, m.handling.Present occurrence carrier (.transmitted channel) ∧ m.loginPage occurrence ∧
    (m.handling.information occurrence = m.username occurrence ∨ m.handling.information occurrence = m.password occurrence) ∧
    m.channelEndpoints channel = some (m.client occurrence, m.server occurrence) ∧
    ¬ m.adequate occurrence carrier channel (m.handling.information occurrence)

theorem adequateLoginProtection_excludes_unprotectedLogin
    {m : LoginProtection Occurrence Information Carrier Resource Channel Endpoint} {occurrence}
    (secure : ∀ carrier channel, m.handling.Present occurrence carrier (.transmitted channel) →
      m.loginPage occurrence →
      (m.handling.information occurrence = m.username occurrence ∨ m.handling.information occurrence = m.password occurrence) →
      m.channelEndpoints channel = some (m.client occurrence, m.server occurrence) →
      m.adequate occurrence carrier channel (m.handling.information occurrence)) :
    ¬ UnprotectedLoginCredentials m occurrence := by
  rintro ⟨carrier, channel, present, login, part, direction, inadequate⟩
  exact inadequate (secure carrier channel present login part direction)

/-- This implication needs capability premises; catalog parentage supplies no
proof that inadequate login protection enables credential recovery. -/
theorem unprotectedLogin_with_recovery_implies_insufficientCredentials
    {m : LoginProtection Occurrence Information Carrier Resource Channel Endpoint}
    {credentials : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {occurrence}
    (same : credentials.disclosure.handling = m.handling)
    (credential : credentials.authenticationCredential (m.handling.information occurrence))
    (susceptible : ∀ carrier channel, m.handling.Present occurrence carrier (.transmitted channel) →
      ¬ m.adequate occurrence carrier channel (m.handling.information occurrence) →
      ∃ actor, ¬ credentials.disclosure.authorized actor (m.handling.information occurrence) ∧
        credentials.disclosure.canObserve actor (.transmitted channel) carrier ∧
        credentials.disclosure.canRecover actor carrier (m.handling.information occurrence))
    (bad : UnprotectedLoginCredentials m occurrence) : InsufficientlyProtectedCredentials credentials occurrence := by
  rcases bad with ⟨carrier, channel, present, _, _, _, inadequate⟩
  rcases susceptible carrier channel present inadequate with ⟨actor, unauthorized, observes, recovers⟩
  rw [InsufficientlyProtectedCredentials, same]
  exact ⟨credential, carrier, .transmitted channel, actor, present, unauthorized, observes, recovers⟩

end CWE
