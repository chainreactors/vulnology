import Vulnology.Theories.Material
import Vulnology.CWE.SqlQueryAccess
import Vulnology.CWE.SqlReplaySource
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.SQLQuery.Source

structure Report extends Header where
  relation : String
  site : Nat
  relation_kind : String
  base_table : String
  plan : String
  path : String
  loops : Nat
  table_rows : Nat
  visited_rows : Nat
  deriving Lean.FromJson

structure Approval where
  revisions : Revisions
  rangeThresholds : Option RangeThresholds
  deriving Lean.FromJson

inductive Question where
  | sequential | range

inductive Criterion where
  | sequential | range (thresholds : RangeThresholds)

structure Evidence where
  criterion : Criterion
  access : Access

def Evidence.meaning (e : Evidence) : Prop :=
  match e.criterion with
  | .sequential => SequentialSearchWithoutIndex e.access.replay
  | .range p => ExcessiveIndexRangeScan e.access.replay p

def Evidence.violated (e : Evidence) : Bool :=
  match e.criterion with
  | .sequential => decide e.access.sequential
  | .range p => decide (e.access.wideRange p)

theorem Evidence.correct (e : Evidence) : e.violated = true ↔ e.meaning := by
  cases e with
  | mk criterion access =>
    cases criterion <;> simp [violated, meaning, replay_sequential_iff, replay_range_iff]

def Report.access (r : Report) : Except Failure Access := do
  if !r.hasEngine || r.plan.isEmpty then throw .missingEngine
  let path ← match r.path with
    | "tableTraversal" => pure Path.tableTraversal
    | "indexTraversal" => pure Path.indexTraversal
    | "indexPoint" => pure Path.indexPoint
    | "indexRange" => pure Path.indexRange
    | _ => throw .unknownPath
  if r.loops != 1 || r.visited_rows > r.table_rows ||
    ((path == .tableTraversal || path == .indexTraversal) && r.visited_rows != r.table_rows) ||
    (path == .indexPoint && r.visited_rows > 1) then throw .inconsistentCounts
  return ⟨path, r.table_rows, r.visited_rows⟩

def inspect (question : Question) (r : Report) (query : String) (revisions : Revisions)
    (approval : Option Approval) : Except Failure Evidence := do
  let a ← r.approved "witness-sqlite-query/1" revisions approval Approval.revisions
  if (r.relation_kind != "table" && r.relation_kind != "view") || r.base_table.isEmpty ||
     (r.relation_kind == "table" && !sameIdentifier r.relation r.base_table) then throw .unknownRelation
  if !SourceByteSpan.identifier query r.site r.relation then throw .wrongSite
  let access ← r.access
  let criterion ← match question with
    | .sequential => pure Criterion.sequential
    | .range => Criterion.range <$> CheckedInput.require .missingThresholds a.rangeThresholds
  return ⟨criterion, access⟩

def assess (q r source revisions approval) := (inspect q r source revisions approval).map Evidence.violated

theorem positive_iff (q r source revisions a) : assess q r source revisions a = .ok true ↔
    ∃ e, inspect q r source revisions a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (q r source revisions a) : assess q r source revisions a = .ok false ↔
    ∃ e, inspect q r source revisions a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (q r source revisions a reason) : assess q r source revisions a = .error reason ↔
    inspect q r source revisions a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.SQLQuery.Source
