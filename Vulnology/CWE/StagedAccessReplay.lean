import Vulnology.CWE.StagedAccessDecision
import Vulnology.CWE.StagedSignInSource

namespace CWE.StagedAccessReplay

open StagedSignInSource StagedAccessDecision

/-- Every Boolean primary result and optional secondary result has its own
execution. The first run supplies the shared CPython and call-site identity. -/
abbrev Runs := Bool → Option Bool → Report

inductive Error where
  | differentInterpreter | differentSites | observation (reason : StagedSignInSource.Error)
  deriving DecidableEq

def outcome (runs : Runs) (source revision entry : String) (primary : Bool) (additional : Option Bool) :
    Except Error Bool := do
  let report := runs primary additional
  let first := runs false none
  if report.python != first.python || report.python_sha256 != first.python_sha256 then
    throw .differentInterpreter
  if report.parameters != first.parameters || report.entrySite != first.entrySite ||
      report.primarySite != first.primarySite || report.additionalSite != first.additionalSite then
    throw .differentSites
  let attempt : Invocation := ⟨true, .password, additional.map (fun _ => .device), primary, additional⟩
  let _ ← (StagedSignInSource.inspect report source revision entry attempt).mapError Error.observation
  return report.decision

def observes (read : Bool → Option Bool → Except Error Bool) (requireAdditional : Bool → Bool)
    (gate : Gate) : Prop :=
  ∀ mode v, read (v .primary) (if requireAdditional mode then some (v .additional) else none) = .ok (gate mode v)

/-- The six possible receipts specify the entire gate for any fixed mode
policy. Receipt errors cannot satisfy the binding to a completed Boolean. -/
theorem gate_of_outcomes {read : Bool → Option Bool → Except Error Bool}
    (complete : ∀ p a, read p a = .ok (p && a.all id)) (requireAdditional : Bool → Bool) :
    observes read requireAdditional (fun mode v => if requireAdditional mode then both mode v else primaryOnly mode v) := by
  intro mode v
  cases h : requireAdditional mode <;> simp [h, complete, Option.all, both, primaryOnly]

theorem observed_gate_unique {read requireAdditional first second}
    (a : observes read requireAdditional first) (b : observes read requireAdditional second) : first = second :=
  funext fun mode => funext fun v => Except.ok.inj ((a mode v).symm.trans (b mode v))

theorem classified_gates {read : Bool → Option Bool → Except Error Bool}
    (complete : ∀ p a, read p a = .ok (p && a.all id)) :
    ∃ solo dual stepped, observes read (fun _ => false) solo ∧ observes read (fun _ => true) dual ∧
      observes read id stepped ∧ ∀ w,
      RelianceOnSingleFactorInSecurityDecision (review solo w) () () ∧
      ¬ RelianceOnSingleFactorInSecurityDecision (review dual w) () () ∧
      (RelianceOnSingleFactorInSecurityDecision (review stepped w) () () ↔ w.weight true < w.weight false) :=
  ⟨primaryOnly, both, stepUp, gate_of_outcomes complete (fun _ => false),
    gate_of_outcomes complete (fun _ => true), gate_of_outcomes complete id,
    fun w => ⟨primary_exclusive w, both_required w, predominant_iff w⟩⟩

end CWE.StagedAccessReplay
