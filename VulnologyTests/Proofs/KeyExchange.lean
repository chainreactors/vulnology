import Vulnology.CWE.KeyExchange

namespace VulnologyTests.Proofs.KeyExchange

theorem case_322_actual_exchange_and_same_evidence : (
open CWE CWE.KeyExchange in ∀ (s : Scenario) who, KeyExchangeWithoutEntityAuthentication s.model () who ↔ s.exchanged = true ∧ who = s.actual ∧ ¬ (s.checked = some true ∧ s.claimed = some who ∧ s.validated = some who)
) :=
CWE.KeyExchange.Scenario.characterize

theorem case_322_critical_missing_to_306 : (
open CWE CWE.KeyExchange in ∀ {S A E F : Type} {m : KeyExchange S A E} {site : S} {actor : A}, KeyExchangeWithoutEntityAuthentication m site actor → ∀ parent : CriticalAuthentication S A E F, parent.authentication = m.authentication → (parent.requiresProvableIdentity (parent.functionality site) ∨ parent.significantResources (parent.functionality site)) → m.authentication.check site = none → MissingCriticalAuthentication parent site
) :=
CWE.KeyExchange.to_306

theorem case_322_other_verified_actor_not_missing_check : (
open CWE CWE.KeyExchange in KeyExchangeWithoutEntityAuthentication otherActor.model () 7 ∧ ¬ MissingCriticalAuthentication otherActor.parent ()
) :=
CWE.KeyExchange.checked_other_actor

theorem case_322_noncritical_no_306 : (
open CWE CWE.KeyExchange in KeyExchangeWithoutEntityAuthentication optional.model () 7 ∧ ¬ MissingCriticalAuthentication optional.parent ()
) :=
CWE.KeyExchange.noncritical_exchange

theorem case_322_configured_cipher_no_exchange : (
open CWE CWE.KeyExchange in ¬ KeyExchangeWithoutEntityAuthentication { optional with exchanged := false }.model () 7
) :=
CWE.KeyExchange.idle_cipher

theorem case_322_verified_actual_peer : (
open CWE CWE.KeyExchange in ∀ {S A E : Type} {m : KeyExchange S A E} {site actor}, m.verified site actor → ¬ KeyExchangeWithoutEntityAuthentication m site actor
) :=
CWE.KeyExchange.confirmed_peer

end VulnologyTests.Proofs.KeyExchange
