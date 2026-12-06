import Vulnology.Theories.Material
import Vulnology.CWE.HandlerDispatchTrace
import Vulnology.CWE.CWE430HandlerAssignment
import Vulnology.Theories.CheckedAssessment

namespace CWE.HandlerDispatch.Assignment

structure Requirement where
  required : Bool
  permitted : List Nat
  deriving Lean.FromJson

structure Evidence extends Observation where
  policy : Requirement

/-- Evidence describes just the requested kind at this deployment. -/
def model (e : Evidence) : HandlerAssignment Unit String Nat where
  boundary := ⟨fun _ => True, fun _ => False, fun _ k => k = e.request.kind, fun _ _ => e.policy.required = true⟩
  available _ k := if k = e.request.kind then some e.selected else none
  implemented _ h := if some h = e.selected then some true else none
  specified _ k := k = e.request.kind
  permits _ _ h := h ∈ e.policy.permitted

def violated (e : Evidence) := e.selected.any (fun h => !e.policy.permitted.contains h)

theorem correct (e : Evidence) : violated e = true ↔ DeploymentOfWrongHandler (model e) () := by
  cases eq : e.selected with
  | none => simp [violated, DeploymentOfWrongHandler, WrongHandlerAt, model, eq]
  | some h => simp [violated, DeploymentOfWrongHandler, WrongHandlerAt, model, eq]

def inspect (r : Report) (source sr rr : String) (p : Approval Requirement) : Except Error Evidence := do
  let obs ← HandlerDispatch.inspect r source sr rr p
  let some policy := p.requirement | throw .missingPolicy
  if !policy.permitted.all (fun site => r.functions.any (·.site == site)) then throw .unrelatedHandler
  return ⟨obs, policy⟩

def assess (r source sr rr p) := (inspect r source sr rr p).map violated

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ DeploymentOfWrongHandler (model e) () :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ DeploymentOfWrongHandler (model e) () :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr p reason) : assess r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.HandlerDispatch.Assignment
