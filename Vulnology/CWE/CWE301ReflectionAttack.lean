import Vulnology.CWE.ReflectionRoles
import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.CWE.Reflection

/-! CWE-301, Base, Draft. A target's actual response on another connection is
used to impersonate a trusted peer without holding its key. Protected proof
roles, actual data origins, original pending challenge and two connections
are bound independently; a matching nonce is not an attack witness. -/
namespace CWE

structure AuthenticationReflectionAttack
    (m : AuthenticationReflection Site Identity Actor Connection Key Challenge Response Target Moment)
    (original query reply accepted : Site) : Prop where
  spoofing : AuthenticationSpoofing m.execution accepted
  actual : m.issued original ∧ m.issued query ∧ m.issued reply ∧ m.issued accepted
  roles : m.role original = .serverChallenge ∧ m.role query = .peerChallenge ∧
    m.role reply = .serverProof ∧ m.role accepted = .peerProof
  originalConnection : m.connection original = m.connection accepted
  oracleConnection : m.connection query = m.connection reply
  differentConnections : m.connection original ≠ m.connection query
  sameTarget : m.target original = m.target accepted ∧ m.target query = m.target accepted ∧
    m.target reply = m.target accepted
  sameKey : m.key original = m.key accepted ∧ m.key query = m.key accepted ∧ m.key reply = m.key accepted
  sameIdentity : m.execution.authentication.claimed original = m.execution.authentication.claimed accepted
  sameChallenge : m.challenge query = m.challenge original ∧ m.challenge reply = m.challenge query ∧
    m.challenge accepted = m.challenge query
  querySource : m.source query = some original
  replySource : m.source reply = some query
  acceptedSource : m.source accepted = some reply
  pendingChallenge : m.pending accepted = some original
  ordered : m.before (m.moment original) (m.moment query) ∧ m.before (m.moment query) (m.moment reply) ∧
    m.before (m.moment reply) (m.moment accepted)
  queryCapability : m.canQuery query (m.execution.actor accepted)
  sameActor : m.execution.actor query = m.execution.actor accepted
  withoutKey : ¬ m.knowsKey (m.execution.actor accepted) (m.key accepted)
  trustedClaim : ∃ identity, m.execution.authentication.claimed accepted = some identity ∧
    m.trusted (m.target accepted) identity (m.key accepted)
  targetResponse : ∃ proof, m.response reply = some proof ∧ m.response accepted = some proof ∧
    m.execution.authentication.evidence accepted = some proof ∧
      m.keyed .server (m.key reply) (m.challenge query) proof ∧ m.observed reply (m.execution.actor accepted) proof

theorem authenticationReflection_implies_spoofing
    {m : AuthenticationReflection Site Identity Actor Connection Key Challenge Response Target Moment}
    {original query reply accepted} (h : AuthenticationReflectionAttack m original query reply accepted) :
    AuthenticationSpoofing m.execution accepted := h.spoofing

theorem separatedProofRoles_exclude_authenticationReflection
    {m : AuthenticationReflection Site Identity Actor Connection Key Challenge Response Target Moment}
    {original query reply accepted}
    (separated : ∀ key challenge proof, m.keyed .server key challenge proof → ¬ m.keyed .peer key challenge proof)
    (sufficient : m.execution.authentication.CheckSufficient accepted)
    (enforced : ∀ identity, m.execution.establishes accepted identity → m.execution.authentication.check accepted = some true)
    (interpreted : ∀ proof identity, m.execution.authentication.supports accepted (some proof) identity →
      m.keyed .peer (m.key accepted) (m.challenge accepted) proof) :
    ¬ AuthenticationReflectionAttack m original query reply accepted := by
  intro attack
  rcases attack.targetResponse with ⟨proof, _, _, binding, keyed, _⟩
  rcases attack.spoofing with ⟨_, _, identity, _, _, _, established⟩
  rcases Decision.sound_accepted_implies_property sufficient (enforced identity established) with
    ⟨proven, _, supported⟩
  rw [binding] at supported
  have peer := interpreted proof proven supported
  rw [← attack.sameKey.2.2, attack.sameChallenge.2.2] at peer
  exact separated _ _ _ keyed peer

theorem disconnectedQuery_excludes_authenticationReflection
    {m : AuthenticationReflection Site Identity Actor Connection Key Challenge Response Target Moment}
    {original query reply accepted} (unrelated : m.source query ≠ some original) :
    ¬ AuthenticationReflectionAttack m original query reply accepted := fun attack => unrelated attack.querySource

end CWE
