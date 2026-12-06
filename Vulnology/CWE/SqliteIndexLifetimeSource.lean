import Vulnology.Theories.Material
import Vulnology.CWE.EmergentResource
import Vulnology.CWE.SqlQueryOperationsSource

namespace CWE.EmergentResource.SQLite

open SQLQuery.Source (Header Revisions)
open SQLQuery.OperationSource (TableRead)

structure Reader extends TableRead where
  visited_rows : Nat
  deriving Lean.FromJson

structure Report extends Header where
  reader : Reader
  column : String
  origin : String
  lookup : String
  definition : String
  build_loops : Nat
  indexed_rows : Nat
  index_name : String
  deriving Lean.FromJson

structure Authority where
  principal : String
  capability : String
  designIntended : Option Bool
  threatRelevant : Option Bool
  policyAllows : Option Bool
  deriving Lean.FromJson

structure Approval where
  revisions : Revisions
  table : String
  column : String
  authority : Option Authority
  deriving Lean.FromJson

inductive Question where | formation | finding

inductive Error where
  | replay (reason : SQLQuery.Source.Failure)
  | otherIndex | missingVisits | unsupportedOrigin | inconsistentBuild | unexpectedLookup
  | missingAuthority | unobservedCapability | missingDesign | unknownActor | missingPolicy
  deriving DecidableEq

def Report.built (r : Report) (sql : String) : Except Error Bool := do
  if !r.hasEngine then throw (.replay .missingEngine)
  if !r.reader.valid sql then throw (.replay .wrongSite)
  if r.reader.visited_rows == 0 || r.column.isEmpty then throw .missingVisits
  let table := r.reader.base_table
  let search := "SEARCH " ++ r.reader.alias ++ " USING "
  let key := " (" ++ r.column ++ "=?)"
  match r.origin with
  | "statement" =>
    if !r.index_name.isEmpty || r.build_loops != 1 || r.indexed_rows == 0 ||
        r.indexed_rows != r.reader.table_rows ||
        r.definition != "CREATE AUTOMATIC INDEX ON " ++ table ++ "(" ++ r.column ++ ")" then
      throw .inconsistentBuild
    if r.lookup != search ++ "AUTOMATIC COVERING INDEX" ++ key then throw .unexpectedLookup
    return true
  | "schema" =>
    if r.index_name.isEmpty || r.build_loops != 0 || r.indexed_rows != 0 ||
        r.definition != "CREATE INDEX " ++ r.index_name ++ " ON " ++ table ++ "(" ++ r.column ++ ")" then
      throw .inconsistentBuild
    if ![search ++ "COVERING INDEX " ++ r.index_name ++ key,
         search ++ "INDEX " ++ r.index_name ++ key].contains r.lookup then throw .unexpectedLookup
    return false
  | _ => throw .unsupportedOrigin

/-- The selected resource is an index lifetime, distinct from the physical
table supplying rows. A persistent index already existed before the SELECT. -/
def sample (built : Bool) (design policy : Option Bool) (relevant : Bool) : Sample :=
  { formed := built, prior := !built, design := design, policy := policy, relevant := relevant }

theorem formed_iff (b : Bool) :
    Formation (sample b none none false).model false () true (some false) true ↔ b = true := by
  constructor
  · intro f
    exact f.attributed.1
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,by simp [sample, Sample.model],
      Or.inr rfl,by decide,rfl⟩

inductive Evidence where | formation (built : Bool) | finding (scope : Sample)

def Evidence.meaning : Evidence → Prop
  | .formation b => Formation (sample b none none false).model false () true (some false) true
  | .finding s => s.finding

instance (e : Evidence) : Decidable e.meaning := by
  cases e with
  | formation b => exact decidable_of_iff _ (formed_iff b).symm
  | finding s => exact inferInstanceAs (Decidable s.finding)

def inspect (q : Question) (r : Report) (sql : String) (revisions : Revisions)
    (approval : Option Approval) : Except Error Evidence := do
  let a ← (r.approved "witness-sqlite-index-lifetime/1" revisions approval Approval.revisions).mapError Error.replay
  if a.table != r.reader.base_table || a.column != r.column then throw .otherIndex
  let built ← r.built sql
  match q with
  | .formation => return .formation built
  | .finding =>
    let review ← CheckedInput.require .missingAuthority a.authority
    if review.principal != "sqlite-vm" || review.capability != "equality-lookup" then throw .unobservedCapability
    let design ← CheckedInput.require .missingDesign review.designIntended
    let relevant ← CheckedInput.require .unknownActor review.threatRelevant
    let policy ← CheckedInput.require .missingPolicy review.policyAllows
    return .finding (sample built (some design) (some policy) relevant)

def assess (q r sql revisions a) := (inspect q r sql revisions a).map fun e => decide e.meaning

theorem positive_iff (q r sql revisions a) : assess q r sql revisions a = .ok true ↔
    ∃ e, inspect q r sql revisions a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (q r sql revisions a) : assess q r sql revisions a = .ok false ↔
    ∃ e, inspect q r sql revisions a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (q r sql revisions a reason) : assess q r sql revisions a = .error reason ↔
    inspect q r sql revisions a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.EmergentResource.SQLite
