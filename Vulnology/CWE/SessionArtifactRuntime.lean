import Vulnology.CWE.SessionProtocol
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ControlAuditRuntime

/-! Atomic issuance over a complete host-approved creation batch. Logical
session identity is (application, handle), never bearer material. Authentication
and subsequent protected access use the existing session machine. Artifact is
opaque: the concrete host supplies its equality, including acceptance scope.
This interpreter does not invent random material or infer inventory completeness.
Rejected batches retain the original inputs and a typed first failure; later
requests are not attempted. No issuance effects escape a rejected pure batch. -/
namespace CWE.SessionArtifactRuntime

abbrev Key := Nat × Nat

structure Creation (Artifact : Type) where
  application : Nat
  login : SessionProtocol.Login
  candidate : Option Artifact
  deriving DecidableEq

def Creation.key (request : Creation Artifact) : Key := (request.application, request.login.session)

inductive Selection (Artifact : Type) where
  | perSession
  | shared (artifact : Option Artifact)
  deriving DecidableEq

inductive Failure where
  | unknownInventory
  | missingArtifact (session : Key)
  | duplicateSession (session : Key)
  | reusedArtifact (session : Key)
  | sessionFailure (session : Key) (reason : SessionProtocol.Failure)
  | inconsistentSessionResult (session : Key)
  deriving DecidableEq

structure Issued (Artifact : Type) where
  creation : Creation Artifact
  artifact : Artifact
  core : SessionProtocol.State
  deriving DecidableEq

def create (request : Creation Artifact) (artifact : Artifact) : Except Failure (Issued Artifact) :=
  let core := SessionProtocol.establish SessionProtocol.initial request.login
  match core.audit.head? with
  | some ⟨session, moment, .created⟩ =>
    if session = request.login.session ∧ moment = request.login.moment then
      .ok ⟨request, artifact, core⟩
    else .error (.inconsistentSessionResult request.key)
  | some ⟨_, _, .error reason⟩ => .error (.sessionFailure request.key reason)
  | _ => .error (.inconsistentSessionResult request.key)

def selected (selection : Selection Artifact) (request : Creation Artifact) : Except Failure Artifact :=
  CheckedInput.require (.missingArtifact request.key) (match selection with
    | .perSession => request.candidate
    | .shared artifact => artifact)

def issue [DecidableEq Artifact] (selection : Selection Artifact)
    (seenSessions : List Key) (seenArtifacts : List Artifact) :
    List (Creation Artifact) → Except Failure (List (Issued Artifact))
  | [] => .ok []
  | request :: rest => do
    if request.key ∈ seenSessions then throw (.duplicateSession request.key)
    let artifact ← selected selection request
    if selection = .perSession ∧ artifact ∈ seenArtifacts then throw (.reusedArtifact request.key)
    let issued ← create request artifact
    let remaining ← issue selection (request.key :: seenSessions) (artifact :: seenArtifacts) rest
    pure (issued :: remaining)

inductive Result (Artifact : Type) where
  | rejected (reason : Failure) (inventory : Option (List (Creation Artifact)))
  | completed (sessions : List (Issued Artifact))
  deriving DecidableEq

def evaluate [DecidableEq Artifact] (selection : Selection Artifact)
    (inventory : Option (List (Creation Artifact))) : Result Artifact :=
  let attempt : Except Failure (List (Issued Artifact)) := do
    let requests ← CheckedInput.require .unknownInventory inventory
    issue selection [] [] requests
  match attempt with
  | .error failure => .rejected failure inventory
  | .ok sessions => .completed sessions

inductive Summary where
  | rejected (reason : Failure)
  | issued (count : Nat)
  deriving DecidableEq

def summarize : Result Artifact → Summary
  | .rejected failure _ => .rejected failure
  | .completed sessions => .issued sessions.length

def execute [DecidableEq Artifact] (selection : Selection Artifact) (occurrence : Nat)
    (inventory : Option (List (Creation Artifact))) (history : List (AuditedEvaluation.Audit Summary)) :=
  AuditedEvaluation.record summarize occurrence (evaluate selection inventory) history

inductive AccessFailure where
  | missingArtifact | wrongArtifact | inconsistentSessionResult
  deriving DecidableEq

inductive AccessVerdict where
  | handled (verdict : SessionProtocol.Verdict)
  | error (reason : AccessFailure)
  deriving DecidableEq

structure AccessResult where
  core : SessionProtocol.State
  verdict : AccessVerdict
  deriving DecidableEq

def operate [DecidableEq Artifact] (issued : Issued Artifact) (presented : Option Artifact)
    (moment : Nat) : AccessResult :=
  match presented with
  | none => ⟨issued.core, .error .missingArtifact⟩
  | some artifact =>
    if artifact ≠ issued.artifact then ⟨issued.core, .error .wrongArtifact⟩
    else
      let next := SessionProtocol.handle issued.core ⟨issued.creation.login.session, moment, .access⟩
      match next.audit.head? with
      | some audit => ⟨next, .handled audit.verdict⟩
      | none => ⟨next, .error .inconsistentSessionResult⟩

def access [DecidableEq Artifact] (occurrence : Nat) (issued : Issued Artifact)
    (presented : Option Artifact) (moment : Nat) (history : List (AuditedEvaluation.Audit AccessVerdict)) :=
  AuditedEvaluation.record AccessResult.verdict occurrence (operate issued presented moment) history

end CWE.SessionArtifactRuntime
