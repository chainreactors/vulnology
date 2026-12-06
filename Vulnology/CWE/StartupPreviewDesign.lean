import Vulnology.Theories.Material
import Vulnology.CWE.StartupPreviewTrace
import Vulnology.CWE.RecoveryMenu
import Vulnology.Theories.CheckedAssessment

namespace CWE.StartupPreview.Design

structure Requirement where
  operational : List Mode
  permits : List Mode
  protectedFields : List Field
  deriving Lean.FromJson

/-- For this confidentiality policy, an equally or more secure outcome publishes
a subset of the protected fields. Exposure of different fields may be incomparable. -/
def atLeastAsSecure (fields : List Field) (a b : Mode) : Bool :=
  a.fields.all fun field => !fields.contains field || b.fields.contains field

def menu (o : Observation) (p : Requirement) : RecoveryMenu Mode where
  failed := o.failed
  available := (o.trials.filter fun trial => p.operational.contains trial.1).map Prod.snd
  permitted := p.permits
  atLeastAsSecure := atLeastAsSecure p.protectedFields

def interpret (obs : Observation) (active : Mode) (requirement : Option Requirement) : Except Error (RecoveryMenu Mode) := do
  let some policy := requirement | throw .missingPolicy
  if !policy.operational.contains active then throw .unavailableSetting
  return menu obs policy

def inspect (r : Report) (source sr rr : String) (p : Policy Requirement) : Except Error (RecoveryMenu Mode) := do
  let obs ← StartupPreview.inspect r source sr rr p.toApproval
  interpret obs r.actual.setting p.requirement

def assess (r source sr rr p) := (inspect r source sr rr p).map RecoveryMenu.violated

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ NotFailingSecurely e.model () :=
  CheckedAssessment.positive_iff _ _ _ RecoveryMenu.correct

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ NotFailingSecurely e.model () :=
  CheckedAssessment.negative_iff _ _ _ RecoveryMenu.correct

theorem error_iff (r source sr rr p err) : assess r source sr rr p = .error err ↔
    inspect r source sr rr p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.StartupPreview.Design
