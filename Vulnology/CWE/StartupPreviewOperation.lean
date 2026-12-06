import Vulnology.Theories.Material
import Vulnology.CWE.StartupPreviewTrace
import Vulnology.CWE.StartupObservation
import Vulnology.Theories.CheckedAssessment

namespace CWE.StartupPreview.Operation

inductive Phase where | startup | routine
  deriving DecidableEq, Lean.FromJson

structure Requirement where
  phase : Phase
  securityRelevant : Bool
  deriving Lean.FromJson

structure Evidence extends Observation where
  relevant : Bool

def Evidence.response (e : Evidence) : StartupResponse Mode :=
  if e.actual = .stop then .exited else
    .continued (if e.actual = e.normal then [] else [e.actual])

def model (e : Evidence) := StartupFailure.observed e.failed e.relevant e.response

def violated (e : Evidence) := e.failed && e.relevant && e.actual != .stop && e.actual == e.normal

theorem correct (e : Evidence) : violated e = true ↔ NonExitOnFailedInitialization (model e) () := by
  rw [model, StartupFailure.observed_iff]
  by_cases stop : e.actual = .stop <;> by_cases same : e.actual = e.normal <;>
    simp [violated, Evidence.response, stop, same, and_assoc, *]

def interpret (obs : Observation) (requirement : Option Requirement) : Except Error Evidence := do
  let some policy := requirement | throw .missingPolicy
  if policy.phase != .startup then throw .outsideStartup
  return ⟨obs, policy.securityRelevant⟩

def inspect (r : Report) (source sr rr : String) (p : Policy Requirement) : Except Error Evidence := do
  let obs ← StartupPreview.inspect r source sr rr p.toApproval
  interpret obs p.requirement

def assess (r source sr rr p) := (inspect r source sr rr p).map violated

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ NonExitOnFailedInitialization (model e) () :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ NonExitOnFailedInitialization (model e) () :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr p error) : assess r source sr rr p = .error error ↔
    inspect r source sr rr p = .error error := CheckedAssessment.error_iff _ _ _

end CWE.StartupPreview.Operation
