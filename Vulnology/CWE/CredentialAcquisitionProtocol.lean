import Vulnology.CWE.CredentialAcquisitionModel

/-! Small finite acquisition interpretation, not a real password cracker.
Every plan selects an explicitly approved public seed, known value or guess
from a finite list. Its index bounds the search work; missing inputs and
exhausted budgets have separate explicit audited errors. -/
namespace CWE.CredentialAcquisitionProtocol

structure Context where
  credential : Nat
  used : Bool
  attackerAuthorized : Bool
  budget : Nat
  publicSeeds : List Nat
  known : List Nat
  dictionary : List Nat
  deriving DecidableEq

structure Plan where
  method : CredentialAcquisitionMethod
  index : Nat
  deriving DecidableEq

inductive Failure where
  | budgetExceeded | unavailableInput
  deriving DecidableEq

inductive Result where
  | obtained (credential : Nat)
  | error (reason : Failure)
  deriving DecidableEq

def candidate (context : Context) (plan : Plan) : Option Nat :=
  match plan.method with
  | .calculate => (context.publicSeeds[plan.index]?).map (fun seed => seed * 3 + 1)
  | .derive => (context.known[plan.index]?).map (fun value => value + 1)
  | .reuse => context.known[plan.index]?
  | .guess => context.dictionary[plan.index]?

def run (context : Context) (plan : Plan) : Result :=
  if plan.index + 1 ≤ context.budget then
    match candidate context plan with
    | some credential => .obtained credential
    | none => .error .unavailableInput
  else .error .budgetExceeded

inductive AuditResult where
  | obtained
  | error (reason : Failure)
  deriving DecidableEq

def Result.audit : Result → AuditResult
  | .obtained _ => .obtained
  | .error reason => .error reason

structure Audit where
  method : CredentialAcquisitionMethod
  index : Nat
  budget : Nat
  result : AuditResult
  deriving DecidableEq

def execute (context : Context) (plan : Plan) (history : List Audit) : Result × List Audit :=
  let result := run context plan
  (result, history ++ [⟨plan.method, plan.index, context.budget, result.audit⟩])

def model : CredentialAcquisition Context Unit Nat Plan where
  use := {
    inScope := fun _ => True
    reached := fun _ => True
    deployment := fun _ => ()
    credential := fun context => some context.credential
    kind := fun _ => .password
    purpose := fun _ => .inboundAuthentication
    uses := fun context credential => context.used = true ∧ context.credential = credential
    potentiallyCritical := fun _ => True }
  method := Plan.method
  feasible := fun context plan => plan.index + 1 ≤ context.budget
  produces := fun context plan => match run context plan with
    | .obtained credential => some credential
    | .error _ => none
  attackerAuthorized := fun context _ => context.attackerAuthorized = true

theorem obtained_has_feasible_input {context plan credential}
    (obtained : run context plan = .obtained credential) :
    plan.index + 1 ≤ context.budget ∧ candidate context plan = some credential := by
  unfold run at obtained
  split at obtained
  · rename_i feasible
    split at obtained
    · rename_i value selected
      cases obtained
      exact ⟨feasible, selected⟩
    · contradiction
  · contradiction

end CWE.CredentialAcquisitionProtocol
