import Vulnology.CWE.DatabaseConnectionPooling
import Vulnology.CWE.SqlalchemyWorkload
import Vulnology.Theories.CheckedAssessment

namespace CWE.DatabaseConnection.Source

open SQLQuery.Source (Revisions)

structure Evidence where
  resource : String
  accesses : List (Access String Nat)

abbrev Evidence.meaning (e : Evidence) := DatabaseAccessWithoutConnectionPooling e.accesses e.resource

def inspect (r : Report) (source : String) (revisions : Revisions) (approval : Option Approval) :
    Except Error Evidence := do
  let w ← readWorkload r source revisions approval
  let route := if w.pooled then Route.pooled else Route.unpooled
  return ⟨w.resource, w.leases.flatMap fun l => l.reads.map fun _ => Access.mk w.resource (route l.handle)⟩

def assess (r source revisions a) := (inspect r source revisions a).map fun e => decide e.meaning

theorem positive_iff (r source revisions a) : assess r source revisions a = .ok true ↔
    ∃ e, inspect r source revisions a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source revisions a) : assess r source revisions a = .ok false ↔
    ∃ e, inspect r source revisions a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source revisions a reason) : assess r source revisions a = .error reason ↔
    inspect r source revisions a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.DatabaseConnection.Source
