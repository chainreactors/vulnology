import Vulnology.CWE.HandlerDispatchTrace
import Vulnology.CWE.CWE691ControlFlowManagement
import Vulnology.Theories.ObservedBehavior
import Vulnology.Theories.CheckedAssessment

namespace CWE.HandlerDispatch.Path

abbrev Requirement := List (List Nat)

structure Evidence extends Observation where
  permitted : Requirement

def model (e : Evidence) : ControlFlow.Model Unit Nat Request Nat :=
  SpecifiedBehavior.observed e.entrySite e.request e.trace (· ∈ e.permitted)

def violated (e : Evidence) := !e.permitted.contains e.trace

theorem correct (e : Evidence) : violated e = true ↔ InsufficientControlFlowManagement (model e) () := by
  change _ ↔ SpecifiedBehavior.Violation _ ()
  rw [model, SpecifiedBehavior.observed_violation_iff]
  simp [violated]

def inspect (r : Report) (source sr rr : String) (p : Approval Requirement) : Except Error Evidence := do
  let obs ← HandlerDispatch.inspect r source sr rr p
  let some allowed := p.requirement | throw .missingPolicy
  let paths := [r.sites.path false none, r.sites.path true none] ++
    r.functions.map fun h => r.sites.path true (some h.site)
  if !allowed.all (fun path => paths.contains path) then throw .unrelatedPath
  return ⟨obs, allowed⟩

def assess (r source sr rr p) := (inspect r source sr rr p).map violated

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ InsufficientControlFlowManagement (model e) () :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ InsufficientControlFlowManagement (model e) () :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr p reason) : assess r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.HandlerDispatch.Path
