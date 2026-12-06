import Vulnology.CWE.IterationRuntime
import Vulnology.CWE.IterationLimitsModel

/-! Admission limits the independently requested total iterations before using
the existing real small-step loop. Runtime fuel is only an observation budget.
No second interpreter or default environment is introduced. -/
namespace CWE.IterationLimitsRuntime

open IterationRuntime

inductive Failure where
  | missingInput | missingAllowance | iterationLimit (requested allowance : Nat)
  deriving DecidableEq
inductive Evaluation where
  | rejected (reason : Failure)
  | executed (actual : IterationRuntime.Evaluation)
  deriving DecidableEq

def evaluate (request : Request) : Evaluation :=
  match request.input, request.allowance with
  | none, _ => .rejected .missingInput
  | _, none => .rejected .missingAllowance
  | some input, some allowance =>
      if input ≤ allowance then
        .executed (IterationRuntime.evaluate (.loop .decreasing) request)
      else .rejected (.iterationLimit input allowance)

def unbounded (request : Request) : Evaluation :=
  .executed (IterationRuntime.evaluate (.loop .decreasing) request)

def counted : Event → Bool
  | .iteration _ _ _ => true
  | .called _ _ _ | .base | .popped _ _ _ | .returned _ => false

def model (guarded : Bool) (allowance : Nat) : IterationLimit Nat IterationRuntime.State IterationRuntime.Event where
  inScope := fun _ => True
  initial := initial (.loop .decreasing)
  step := fun input before event after =>
    (guarded = false ∨ input ≤ allowance) ∧
    Step (.loop .decreasing) allowance before event after
  counted := counted
  allowance := fun _ => allowance

inductive Summary where
  | rejected (reason : Failure)
  | executed (actual : IterationRuntime.Summary)
  deriving DecidableEq
def summary : Evaluation → Summary
  | .rejected reason => .rejected reason
  | .executed actual => .executed (summarize (present .actual actual))
abbrev Audit := AuditedEvaluation.Audit Summary
def execute (operation : Request → Evaluation) (request : Request) (history : List Audit) : Evaluation × List Audit :=
  AuditedEvaluation.record summary request.occurrence (operation request) history

end CWE.IterationLimitsRuntime
