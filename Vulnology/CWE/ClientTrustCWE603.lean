import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.CWE.ClientTrustCWE602

/-! CWE-603, Base, Draft. Real client authentication is omitted by the
modified client, server code performs no authentication check, and the same
unsupported claimed identity is actually established for protected access. -/
namespace CWE

universe u v w x y z
variable {Site : Type u} {Field : Type v} {Value : Type w} {Actor : Type x}
variable {Identity : Type y} {Evidence : Type z}

structure ClientSideAuthentication (Site : Type u) (Field : Type v) (Value : Type w) (Actor : Type x)
    (Identity : Type y) (Evidence : Type z) where
  client : ClientTrust Site Field Value Actor
  authentication : AuthenticationExecution Site Identity Evidence Actor
  authenticates : Site → Prop
  sameActor : ∀ site, authentication.actor site = client.security.actor site

abbrev UseOfClientSideAuthentication
    (m : ClientSideAuthentication Site Field Value Actor Identity Evidence) (site : Site) : Prop :=
  m.client.security.Applies site ∧ m.client.protectsServer site ∧ m.authenticates site ∧
    (∃ field original, m.client.BypassedClient site field original ∧
      m.client.clientCheck site (m.client.security.input.actual site) = none) ∧
    m.authentication.authentication.check site = none ∧
    m.authentication.EstablishedClaim site ∧ ¬ m.authentication.authentication.Proven site

theorem serverAuthenticationChecked_excludes_clientSideAuthentication
    {m : ClientSideAuthentication Site Field Value Actor Identity Evidence} {site}
    (performed : ∃ decision, m.authentication.authentication.check site = some decision) :
    ¬ UseOfClientSideAuthentication m site := by
  rintro ⟨_, _, _, _, absent, _⟩
  rcases performed with ⟨_, checked⟩
  rw [absent] at checked
  cases checked

theorem serverAuthenticationEnforced_excludes_clientSideAuthentication
    {m : ClientSideAuthentication Site Field Value Actor Identity Evidence} {site}
    (sufficient : m.authentication.authentication.CheckSufficient site)
    (enforced : ∀ identity, m.authentication.establishes site identity →
      m.authentication.authentication.check site = some true) :
    ¬ UseOfClientSideAuthentication m site := by
  rintro ⟨_, _, _, _, _, established, unsupported⟩
  rcases established.2.2 with ⟨identity, _, _, actual⟩
  exact sufficientEnforcedAuthentication_excludes_unsupportedEstablishment sufficient enforced unsupported identity actual

end CWE
