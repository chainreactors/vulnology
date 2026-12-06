import Vulnology.CWE.AuthenticationOutcome
import Vulnology.CWE.AuthenticationProtocol

/-! Approved identity-establishment context. Actor and material capabilities
come from the host; a claimant cannot set them by adding request fields. The
existing credential verifier remains independent of actual actor legitimacy.
Its issuer/subject/challenge equations alone do not prove possession soundness. -/
namespace CWE.AuthenticationEntryProtocol

open AuthenticationProtocol

structure Attempt where
  request : Request
  actor : Nat
  held : List Credential
  feasible : Bool
  deriving DecidableEq

def enter (check : Request → Option Bool) (attempt : Attempt) : AuthenticationOutcome Nat :=
  AuthenticationOutcome.gated attempt.request.claim (check attempt.request)

def repaired : Attempt → AuthenticationOutcome Nat := enter AuthenticationProtocol.repaired

def subjectOnly : Attempt → AuthenticationOutcome Nat := enter AuthenticationProtocol.subjectOnly

def omitChallenge : Attempt → AuthenticationOutcome Nat := enter AuthenticationProtocol.omitChallenge

def ignoredDecision (attempt : Attempt) : AuthenticationOutcome Nat :=
  ⟨AuthenticationProtocol.repaired attempt.request, attempt.request.claim⟩

def missingDecision (attempt : Attempt) : AuthenticationOutcome Nat := ⟨none, attempt.request.claim⟩

def rejectAll (_ : Attempt) : AuthenticationOutcome Nat := ⟨some false, none⟩

end CWE.AuthenticationEntryProtocol
