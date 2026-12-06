import Vulnology.CWE.AuthenticationModel

namespace CWE

/-- A site includes the exchange occurrence and the participant whose view is
being assessed. 'withActor' records who actually participated in key exchange. -/
structure KeyExchange (Site Actor Evidence : Type) where
  authentication : Authentication Site Actor Evidence
  withActor : Site → Actor → Prop

def KeyExchange.verified (m : KeyExchange S A E) (site : S) (actor : A) : Prop :=
  m.authentication.check site = some true ∧ m.authentication.claimed site = some actor ∧
    m.authentication.supports site (m.authentication.evidence site) actor

def KeyExchangeWithoutEntityAuthentication (m : KeyExchange S A E) (site : S) (actor : A) : Prop :=
  m.authentication.inScope site ∧ m.authentication.reached site ∧ m.withActor site actor ∧ ¬ m.verified site actor

namespace KeyExchange

theorem to_306 {m : KeyExchange S A E} {site : S} {actor : A}
    (child : KeyExchangeWithoutEntityAuthentication m site actor)
    (parent : CriticalAuthentication S A E F) (same : parent.authentication = m.authentication)
    (critical : parent.requiresProvableIdentity (parent.functionality site) ∨ parent.significantResources (parent.functionality site))
    (absent : m.authentication.check site = none) : MissingCriticalAuthentication parent site := by
  exact ⟨same ▸ child.1,same ▸ child.2.1,critical,same ▸ absent⟩

theorem no_exchange {m : KeyExchange S A E} {site actor} (idle : ¬ m.withActor site actor) :
    ¬ KeyExchangeWithoutEntityAuthentication m site actor := fun h => idle h.2.2.1

theorem confirmed_peer {m : KeyExchange S A E} {site actor} (verified : m.verified site actor) :
    ¬ KeyExchangeWithoutEntityAuthentication m site actor := fun h => h.2.2.2 verified

/-- Small abstract decision tables isolate actor identity, exchange completion
and whether a check occurred; no network operations appear in these examples. -/
structure Scenario where
  exchanged : Bool
  actual : Nat
  claimed : Option Nat
  validated : Option Nat
  checked : Option Bool
  critical : Bool

def Scenario.model (s : Scenario) : KeyExchange Unit Nat (Option Nat) where
  authentication := ⟨fun _ => True,fun _ => True,fun _ => s.critical = true,fun _ => s.claimed,
    fun _ => s.validated,fun _ proof who => proof = some who,fun _ => s.checked⟩
  withActor := fun _ who => s.exchanged = true ∧ who = s.actual

def Scenario.parent (s : Scenario) : CriticalAuthentication Unit Nat (Option Nat) Unit :=
  ⟨s.model.authentication, id, fun _ => s.critical = true, fun _ => False⟩

theorem Scenario.characterize (s : Scenario) (who : Nat) : KeyExchangeWithoutEntityAuthentication s.model () who ↔
    s.exchanged = true ∧ who = s.actual ∧
      ¬ (s.checked = some true ∧ s.claimed = some who ∧ s.validated = some who) := by
  simp [KeyExchangeWithoutEntityAuthentication,model,verified,and_assoc]

def otherActor : Scenario := ⟨true,7,some 7,some 3,some true,true⟩
theorem checked_other_actor : KeyExchangeWithoutEntityAuthentication otherActor.model () 7 ∧
    ¬ MissingCriticalAuthentication otherActor.parent () := by
  refine ⟨(Scenario.characterize ..).2 (by decide),?_⟩
  exact performedAuthentication_excludes_missingCriticalAuthentication ⟨true,rfl⟩

def optional : Scenario := ⟨true,7,none,none,none,false⟩
theorem noncritical_exchange : KeyExchangeWithoutEntityAuthentication optional.model () 7 ∧
    ¬ MissingCriticalAuthentication optional.parent () := by
  refine ⟨(Scenario.characterize ..).2 (by decide),?_⟩
  rintro ⟨_,_,(duty | cost),_⟩
  · cases duty
  · exact cost

theorem idle_cipher : ¬ KeyExchangeWithoutEntityAuthentication { optional with exchanged := false }.model () 7 :=
  no_exchange (fun h => Bool.noConfusion h.1)

end KeyExchange
end CWE
