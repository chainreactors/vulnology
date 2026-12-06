import Vulnology.CWE.AuthenticationProtocol

/-! A pure executable authentication checklist. Evaluation eagerly maps every
selected check before combining its decisions, retaining the performed checks.
The credential verifier result and reference request context have the same
host-approved meaning as AuthenticationProtocol; no cryptographic theorem is
introduced by the checklist. -/
namespace CWE.AuthenticationStepProtocol

open AuthenticationProtocol

inductive Step where
  | issuer | subject | challenge | verification
  deriving DecidableEq

abbrev Evaluation := Option Bool × List Step

def passes (request : Request) (step : Step) : Bool :=
  match request.claim, request.credential with
  | some identity, some proof =>
    match step with
    | .issuer => decide (proof.issuer = request.issuer)
    | .subject => decide (proof.subject = identity)
    | .challenge => decide (proof.challenge = request.challenge)
    | .verification => proof.verified
  | _, _ => false

def evaluate (request : Request) (checks : List Step) : Evaluation :=
  let evaluated := checks.map (fun step => (step, passes request step))
  (some (evaluated.all Prod.snd), evaluated.map Prod.fst)

def allSteps : List Step := [.issuer, .subject, .challenge, .verification]

def repaired (request : Request) : Evaluation := evaluate request allSteps

theorem repaired_refines_reference (request) : (repaired request).1 = AuthenticationProtocol.repaired request := by
  cases claimed : request.claim <;> cases presented : request.credential <;>
    simp [repaired, evaluate, allSteps, passes, AuthenticationProtocol.repaired,
      valid, supports, claimed, presented, Bool.and_assoc]

theorem repaired_records_steps (request) : (repaired request).2 = allSteps := rfl

end CWE.AuthenticationStepProtocol
