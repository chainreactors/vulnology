import Vulnology.Theories.Material
import Vulnology.CWE.LoopPlatformRoutes
import Vulnology.CWE.CallableDataAccessReport
import Vulnology.Theories.SourceBracedBody
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourceJsonObservation

namespace CWE.LoopPlatform.Go

structure LoopLocation where
  site : Nat
  body : SourceByteSpan
  deriving Lean.FromJson

structure Region extends LoopLocation where
  condition : Option SourceByteSpan

structure ReportedRegion extends LoopLocation where
  condition : Option (Option SourceByteSpan)

instance : Lean.FromJson ReportedRegion where
  fromJson? json := do
    return ⟨← Lean.fromJson? json, ← SourceJson.observedField json "condition"⟩

structure Report extends CallableDataAccess.Source.Report where
  loops : List ReportedRegion
  deriving Lean.FromJson

structure Target where
  binding : Nat
  operation : String
  deriving BEq, Lean.FromJson

structure PathEffects where
  via : List String
  resources : List String
  deriving Lean.FromJson

structure Summary extends Target where
  complete : Bool
  paths : List PathEffects
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  summaries : List Summary
  deriving Lean.FromJson

inductive Error where
  | source (reason : SourceOperands.Error) | missingReview | differentSource | differentReport
  | missingCondition (site : Nat) | invalidRegion (site : Nat) | missingSummary (site : Nat) | ambiguousSummary (site : Nat)
  | incompleteSummary (site : Nat) | invalidPath (site : Nat) | unusedSummary
  deriving DecidableEq

def Region.includes (loop : Region) (part : Part) (site : Nat) : Bool :=
  match part with
  | .body => loop.body.containsSite site
  | .condition => loop.condition.any (·.containsSite site)

private def Report.checkLoops (r : Report) (source : String) : Except Error (List Region) := do
  let mut regions := []
  let mut prior := r.caller.site
  let mut enclosing : List SourceByteSpan := []
  for observed in r.loops do
    let condition ← CheckedInput.require (.missingCondition observed.site) observed.condition
    let loop : Region := ⟨observed.toLoopLocation, condition⟩
    let invalid := Error.invalidRegion loop.site
    if loop.site ≤ prior || !SourceByteSpan.identifier source loop.site "for" ||
        loop.site + 3 ≥ loop.body.start_byte || loop.body.end_byte + 1 ≥ r.caller.declaration.end_byte ||
        !loop.body.bracedBody source then throw invalid
    if let some cond := loop.condition then
      if cond.start_byte < loop.site + 3 || cond.start_byte ≥ cond.end_byte ||
          cond.end_byte ≥ loop.body.start_byte || (cond.read source).isNone then throw invalid
    enclosing := enclosing.dropWhile (fun span => span.end_byte < loop.site)
    if enclosing.head?.any (fun span => loop.site < span.start_byte || span.end_byte ≤ loop.body.end_byte) then
      throw invalid
    enclosing := loop.body :: enclosing
    prior := loop.site
    regions := loop :: regions
  return regions.reverse

private def target (resource : CallableDataAccess.Resource Nat) (method : String) : Target :=
  match resource with
  | .file binding => ⟨binding, "(*os.File)." ++ method⟩
  | .manager binding => ⟨binding, "(*database/sql.DB)." ++ method⟩

structure Evidence where
  loops : List Region
  uses : List (Nat × Route String String)

def inspect (r : Report) (source sr rr : String) (approval : Option Review) : Except Error Evidence := do
  let a ← CheckedInput.require .missingReview approval
  if !SourceDigest.isSha256 sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  let sites ← (r.read a.scope source "witness-loop-data-access-source/1").mapError Error.source
  let regions ← r.checkLoops source
  let summaries := a.summaries.map fun s => (s.toTarget, s)
  let mut used := []
  let mut paths := []
  for ((site, resource), call) in sites.zip r.accesses do
    let key := target resource call.method
    let s ← CheckedInput.lookupUnique (.missingSummary site) (.ambiguousSummary site) key summaries
    if !s.complete then throw (.incompleteSummary site)
    for path in s.paths do
      if path.via.any String.isEmpty || path.resources.any String.isEmpty then throw (.invalidPath site)
      paths := (site, ⟨key.operation, path.via, path.resources⟩) :: paths
    used := key :: used
  if a.summaries.any (fun s => !used.contains s.toTarget) then throw .unusedSummary
  return ⟨regions, paths.reverse⟩

def Evidence.program (e : Evidence) : Program Region Nat (Route String String) String where
  contains loop part site := loop ∈ e.loops ∧ loop.includes part site = true
  starts site route := (site, route) ∈ e.uses
  calls := Route.step
  consumes := Route.terminal

abbrev Evidence.violation (e : Evidence) := ExcessivePlatformResourceConsumptionWithinLoop e.program

def check (e : Evidence) := e.uses.any fun (site, route) =>
  !route.resources.isEmpty && e.loops.any fun loop => loop.includes .body site || loop.includes .condition site

theorem correct (e : Evidence) : check e = true ↔ e.violation := by
  simp only [check, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    Bool.or_eq_true]
  constructor
  · rintro ⟨⟨site, route⟩, used, resources, loop, present, inside⟩
    obtain ⟨stop, resource, reachable, consumes⟩ := (Route.consumer_iff route).mpr resources
    rcases inside with body | condition
    · exact ⟨loop, .body, site, route, stop, resource, ⟨present, body⟩, used, reachable, consumes⟩
    · exact ⟨loop, .condition, site, route, stop, resource, ⟨present, condition⟩, used, reachable, consumes⟩
  · rintro ⟨loop, part, site, route, stop, resource, ⟨present, inside⟩, used, reachable, consumes⟩
    refine ⟨(site, route), used, (Route.consumer_iff route).mp ⟨stop, resource, reachable, consumes⟩,
      loop, present, ?_⟩
    cases part with
    | body => exact Or.inl inside
    | condition => exact Or.inr inside

def assess (r source sr rr a) := (inspect r source sr rr a).map check

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.LoopPlatform.Go
