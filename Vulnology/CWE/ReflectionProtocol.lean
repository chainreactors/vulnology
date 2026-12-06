import Vulnology.CWE.ReflectionRoles
import Vulnology.CWE.AuthenticationOutcome

/-! Symbolic protected proof atoms and an actual four-event reflection exchange.
Key values are identifiers. Constructing a Lean atom does not grant an actor
possession; only the observed target reply supplies the modeled capability.
No concrete cipher, MAC, random generator or network runtime is implemented. -/
namespace CWE.ReflectionProtocol

inductive Purpose where
  | shared
  | server
  | peer
  deriving DecidableEq

inductive Proof where
  | sealed (key : Nat) (purpose : Purpose) (challenge : Nat)
  deriving DecidableEq

inductive QueryChoice where
  | reflect
  | unrelated (challenge : Nat)
  deriving DecidableEq

structure Setup where
  originalConnection : Nat
  oracleConnection : Nat
  target : Nat
  oracleTarget : Nat
  identity : Nat
  oracleIdentity : Nat
  actor : Nat
  originalKey : Nat
  oracleKey : Nat
  challenge : Nat
  choice : QueryChoice
  feasible : Bool
  oracleEnabled : Bool
  replyVisible : Bool
  knowsKey : Bool
  deriving DecidableEq

structure ExchangeEvent where
  id : Nat
  role : ReflectionRole
  connection : Nat
  target : Nat
  key : Nat
  challenge : Nat
  actor : Nat
  claimed : Option Nat
  response : Option Proof
  source : Option Nat
  pending : Option Nat
  moment : Nat
  deriving DecidableEq

inductive FailureKind where
  | unreachable
  | sameConnection
  | oracleUnavailable
  | responseUnavailable
  deriving DecidableEq

structure Failure where
  kind : FailureKind
  connection : Nat
  target : Nat
  afterEvent : Option Nat
  deriving DecidableEq

structure Transcript where
  events : List ExchangeEvent
  errors : List Failure
  outcome : AuthenticationOutcome Nat
  deriving DecidableEq

def serverProof (key challenge : Nat) : Proof := .sealed key .server challenge

def peerProof (key challenge : Nat) : Proof := .sealed key .peer challenge

def sharedProof (key challenge : Nat) : Proof := .sealed key .shared challenge

def checkPeer (identity key challenge : Nat) (proof : Proof) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated (some identity) (some (proof == peerProof key challenge))

def checkShared (identity key challenge : Nat) (proof : Proof) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated (some identity) (some (proof == sharedProof key challenge))

def checkServerRole (identity key challenge : Nat) (proof : Proof) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated (some identity) (some (proof == serverProof key challenge))

def ignorePeerRejection (identity key challenge : Nat) (proof : Proof) : AuthenticationOutcome Nat :=
  ⟨some (proof == peerProof key challenge), some identity⟩

def first (setup : Setup) : ExchangeEvent :=
  ⟨0, .serverChallenge, setup.originalConnection, setup.target, setup.originalKey, setup.challenge,
    setup.actor, some setup.identity, none, none, none, 0⟩

def query (setup : Setup) : ExchangeEvent :=
  match setup.choice with
  | .reflect => ⟨1, .peerChallenge, setup.oracleConnection, setup.oracleTarget, setup.oracleKey, setup.challenge,
      setup.actor, some setup.oracleIdentity, none, some 0, none, 1⟩
  | .unrelated challenge => ⟨1, .peerChallenge, setup.oracleConnection, setup.oracleTarget, setup.oracleKey, challenge,
      setup.actor, some setup.oracleIdentity, none, none, none, 1⟩

def reply (respond : Nat → Nat → Proof) (setup : Setup) : ExchangeEvent :=
  ⟨2, .serverProof, setup.oracleConnection, setup.oracleTarget, setup.oracleKey, (query setup).challenge,
    setup.actor, some setup.oracleIdentity, some (respond setup.oracleKey (query setup).challenge), some 1, none, 2⟩

def submission (respond : Nat → Nat → Proof) (setup : Setup) : ExchangeEvent :=
  ⟨3, .peerProof, setup.originalConnection, setup.target, setup.originalKey, setup.challenge,
    setup.actor, some setup.identity, some (respond setup.oracleKey (query setup).challenge), some 2, some 0, 3⟩

def stopped (events : List ExchangeEvent) (kind : FailureKind) (setup : Setup) (afterEvent : Option Nat) : Transcript :=
  ⟨events, [⟨kind, setup.oracleConnection, setup.oracleTarget, afterEvent⟩], ⟨none, none⟩⟩

def withEndpoints (respond : Nat → Nat → Proof) (accept : Nat → Nat → Nat → Proof → AuthenticationOutcome Nat)
    (setup : Setup) : Transcript :=
  if setup.feasible = false then stopped [] .unreachable setup none
  else if setup.originalConnection = setup.oracleConnection then stopped [first setup] .sameConnection setup (some 0)
  else if setup.oracleEnabled = false then stopped [first setup, query setup] .oracleUnavailable setup (some 1)
  else if setup.replyVisible = false then stopped [first setup, query setup, reply respond setup] .responseUnavailable setup (some 2)
  else ⟨[first setup, query setup, reply respond setup, submission respond setup], [],
    accept setup.identity setup.originalKey setup.challenge (respond setup.oracleKey (query setup).challenge)⟩

def repaired : Setup → Transcript := withEndpoints serverProof checkPeer

def shared : Setup → Transcript := withEndpoints sharedProof checkShared

def wrongRole : Setup → Transcript := withEndpoints serverProof checkServerRole

def ignored : Setup → Transcript := withEndpoints serverProof ignorePeerRejection

def sourceEvent (events : List ExchangeEvent) (reference : Option Nat) : Option ExchangeEvent :=
  reference.bind fun reference => events.find? fun event => event.id == reference

end CWE.ReflectionProtocol
