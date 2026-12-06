import Vulnology.Theories.Material
import Vulnology.CWE.SqlQueryOperations
import Vulnology.CWE.SqlReplaySource
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.SQLQuery.OperationSource

open Source (Header Revisions Failure)

structure Site where
  site : Nat
  spelling : String
  deriving Lean.FromJson

structure TableRead where
  relation : String
  site : Nat
  relation_kind : String
  base_table : String
  alias : String
  table_rows : Nat
  loops : Nat
  deriving Lean.FromJson

structure Report extends Header where
  joins : List Site
  subqueries : List Site
  accesses : List TableRead
  deriving Lean.FromJson

structure Limits where
  minimumTableRows : Nat
  minimumJoins : Nat
  minimumSubqueries : Nat
  counting : String
  deriving Lean.FromJson

structure Approval where
  revisions : Revisions
  limits : Option Limits
  deriving Lean.FromJson

inductive Error where
  | replay (reason : Failure)
  | unknownCountingPolicy | duplicateSite | incompleteAccesses
  deriving DecidableEq

structure Evidence where
  query : Operations String
  limits : OperationThresholds

abbrev Evidence.meaning (e : Evidence) := ExcessiveQueryOperationsOnLargeTable e.query e.limits

def Site.matches (s : Site) (sql keyword : String) : Bool :=
  SourceByteSpan.identifier sql s.site s.spelling && Source.sameIdentifier s.spelling keyword

def TableRead.valid (t : TableRead) (sql : String) : Bool :=
  t.relation_kind == "table" && Source.sameIdentifier t.relation t.base_table &&
    !t.alias.isEmpty && t.loops > 0 && SourceByteSpan.identifier sql t.site t.relation

def inspect (r : Report) (sql : String) (revisions : Revisions) (approval : Option Approval) :
    Except Error Evidence := do
  let a ← (r.approved "witness-sqlite-operations/1" revisions approval Approval.revisions).mapError Error.replay
  if !r.hasEngine then throw (.replay .missingEngine)
  if !r.joins.all (·.matches sql "join") || !r.subqueries.all (·.matches sql "select") then throw (.replay .wrongSite)
  let sites := (r.joins ++ r.subqueries).map Site.site ++ r.accesses.map TableRead.site
  if !sites.Nodup then throw .duplicateSite
  if r.accesses.length != 1 + r.joins.length + r.subqueries.length ||
     !(r.accesses.map TableRead.alias).Nodup || !r.accesses.all (·.valid sql) then throw .incompleteAccesses
  if !r.accesses.all (fun t => r.accesses.all fun u => t.base_table != u.base_table || t.table_rows == u.table_rows) then
    throw (.replay .inconsistentCounts)
  let limits ← CheckedInput.require (.replay .missingThresholds) a.limits
  let counting ← match limits.counting with
    | "both" => pure CountingPolicy.both
    | "either" => pure CountingPolicy.either
    | _ => throw .unknownCountingPolicy
  return ⟨⟨true, r.accesses.map (fun t => (t.base_table, t.table_rows)), r.joins.length, r.subqueries.length⟩,
    ⟨limits.minimumTableRows, limits.minimumJoins, limits.minimumSubqueries, counting⟩⟩

def assess (r sql revisions a) := (inspect r sql revisions a).map fun e => decide e.meaning

theorem positive_iff (r sql revisions a) : assess r sql revisions a = .ok true ↔
    ∃ e, inspect r sql revisions a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r sql revisions a) : assess r sql revisions a = .ok false ↔
    ∃ e, inspect r sql revisions a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r sql revisions a reason) : assess r sql revisions a = .error reason ↔
    inspect r sql revisions a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.SQLQuery.OperationSource
