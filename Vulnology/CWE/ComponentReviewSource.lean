import Vulnology.Theories.Material
import Vulnology.CWE.SqlalchemyWorkload
import Vulnology.Theories.CheckedAssessment

namespace CWE.ComponentReview

/-- Each policy owns its facts, its precise failure conditions and the proof
that its decision implements its CWE definition. -/
class Assessment (P : Type) (Failure : outParam Type) where
  check : P → Except Failure P
  test : P → Bool
  meaning : P → Prop
  correct : ∀ p, test p = true ↔ meaning p

namespace Source

open DatabaseConnection.Source (PackageBuild Report readWorkload)
open SQLQuery.Source (Revisions)

structure Scope where
  product : String
  asOf : String
  deriving DecidableEq, Lean.FromJson

structure Record (P : Type) where
  scope : Scope
  library : PackageBuild
  policy : P
  deriving Lean.FromJson

structure Approval (P : Type) extends DatabaseConnection.Source.Approval where
  scope : Scope
  record : Option (Record P)
  deriving Lean.FromJson

inductive Error (Failure : Type) where
  | workload (reason : DatabaseConnection.Source.Error)
  | missingRecord | emptyScope | differentProduct | differentTime | differentBuild | policy (reason : Failure)
  deriving DecidableEq

/-- The input workload is part of the approved product and calls this exact
library. The separate dated record supplies the component assessment. -/
def inspect [Assessment P F] (report : Report) (source : String) (revisions : Revisions)
    (approval : Option (Approval P)) : Except (Error F) (Record P) := do
  let a ← CheckedInput.require (.workload (.replay .missingApproval)) approval
  let w ← (readWorkload report source revisions (some a.toApproval)).mapError Error.workload
  let record ← CheckedInput.require .missingRecord a.record
  if a.scope.product.isEmpty || a.scope.asOf.isEmpty then throw .emptyScope
  if record.scope.product != a.scope.product then throw .differentProduct
  if record.scope.asOf != a.scope.asOf then throw .differentTime
  if record.library != w.library then throw .differentBuild
  let policy ← (Assessment.check record.policy).mapError Error.policy
  return {record with policy}

def Record.meaning [Assessment P F] (e : Record P) := Assessment.meaning e.policy

def assess [Assessment P F] (r source revisions) (a : Option (Approval P)) :=
  (inspect r source revisions a).map fun e => Assessment.test e.policy

theorem positive_iff [Assessment P F] (r source revisions) (a : Option (Approval P)) :
    assess r source revisions a = .ok true ↔ ∃ e, inspect r source revisions a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun e => Assessment.correct e.policy)

theorem negative_iff [Assessment P F] (r source revisions) (a : Option (Approval P)) :
    assess r source revisions a = .ok false ↔ ∃ e, inspect r source revisions a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun e => Assessment.correct e.policy)

theorem error_iff [Assessment P F] (r source revisions) (a : Option (Approval P)) (reason) :
    assess r source revisions a = .error reason ↔ inspect r source revisions a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end Source
end CWE.ComponentReview
