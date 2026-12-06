import Vulnology.CWE.SessionModel
import Vulnology.CWE.SessionIdentifierBinding

/-! CWE-384, Compound, Incomplete, Composite. An actual preauthentication
identifier known to the attacker is forced onto the legitimate victim, kept
as an authenticated server-side alias, and then used by that attacker for an
actual protected effect. Guessing an unrelated new identifier is not this
causal fixation chain. Taxonomy Requires edges are not logical implications. -/
namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment Identifier Authority : Type}

structure SessionFixation
    (m : SessionIdentifierBinding Occurrence Session Identity Evidence Actor Moment Identifier Authority)
    (origin association creation use : Occurrence) : Prop where
  actual : m.actual origin ∧ m.actual association ∧ m.actual creation ∧ m.actual use
  inScope : m.inScope creation ∧ m.inScope use
  roles : m.role origin = .preauthentication ∧ m.role association = .association ∧
    m.role creation = .authentication ∧ m.role use = .protectedUse
  ordered : m.lifecycle.before (m.lifecycle.moment origin) (m.lifecycle.moment association) ∧
    m.lifecycle.before (m.lifecycle.moment association) (m.lifecycle.moment creation) ∧
    m.lifecycle.before (m.lifecycle.moment creation) (m.lifecycle.moment use)
  sameAuthority : m.authority origin = m.authority creation ∧
    m.authority association = m.authority creation ∧ m.authority use = m.authority creation
  associationSource : m.source association = some origin
  creationSource : m.source creation = some association
  useSource : m.source use = some origin
  victim : m.actor association = m.lifecycle.authentication.actor creation
  sameAttacker : m.actor origin = m.actor use
  binding : ∃ identifier session identity,
    m.identifier origin = some identifier ∧ m.identifier association = some identifier ∧
    m.identifier creation = some identifier ∧ m.identifier use = some identifier ∧
    m.known origin (m.actor use) identifier ∧
    m.canAssociate association (m.actor use) (m.actor association) identifier ∧
    m.canPresent use (m.actor use) identifier ∧
    m.lifecycle.AuthenticatedSession creation session identity ∧
    m.lifecycle.authentication.legitimate creation (m.actor association) identity ∧
    ¬ m.lifecycle.authentication.legitimate creation (m.actor use) identity ∧
    m.bound creation identifier session ∧ m.resolved use = some session ∧
    m.protectedEffect use session identity

theorem retiredPreauthenticationIdentifier_excludes_sessionFixation
    {m : SessionIdentifierBinding Occurrence Session Identity Evidence Actor Moment Identifier Authority}
    {origin association creation use}
    (retired : ∀ identifier session, m.identifier origin = some identifier → ¬ m.bound creation identifier session) :
    ¬ SessionFixation m origin association creation use := by
  intro attack
  rcases attack.binding with ⟨identifier, session, _, known, _, _, _, _, _, _, _, _, _, bound, _⟩
  exact retired identifier session known bound

theorem protectedEffectsRequireLegitimateActor_excludes_sessionFixation
    {m : SessionIdentifierBinding Occurrence Session Identity Evidence Actor Moment Identifier Authority}
    {origin association creation use}
    (authorized : ∀ session identity, m.protectedEffect use session identity →
      m.lifecycle.authentication.legitimate creation (m.actor use) identity) :
    ¬ SessionFixation m origin association creation use := by
  intro attack
  rcases attack.binding with ⟨_, session, identity, _, _, _, _, _, _, _, _, _, illegitimate, _, _, effect⟩
  exact illegitimate (authorized session identity effect)

end CWE
