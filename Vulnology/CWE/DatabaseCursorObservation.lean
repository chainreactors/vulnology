import Vulnology.Theories.Material
import Vulnology.CWE.DatabaseCursor
import Vulnology.CWE.ResourceTrace
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.DatabaseCursorSource

structure Probe where
  allocation : Nat
  kind : String
  rows : List (List Nat)
  deriving Lean.FromJson

structure Receipt where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sqliteSourceId : String
  query : String
  probeQuery : String
  rows : List (List Nat)
  referenceRows : List (List Nat)
  cleanup : Bool
  observations : List Probe
  trace : List Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  sqliteSourceId : String
  allocation : Nat
  boundary : Nat
  closeDue : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | differentEngine | missingReview | differentSource | differentReport
  | differentScope | invalidSource | differentBoundary | unknownAllocation | unknownDeadline
  | differentTrace | differentQuery | differentRows | incompleteInventory | wrongCursor (site : Nat)
  | invalidProbe (site : Nat) | inconsistentClose (site : Nat)
  deriving DecidableEq

private def Probe.isLive (p : Probe) (site : Nat) : Except Error Bool := do
  if p.allocation != site then throw (.wrongCursor site)
  match p.kind, p.rows with
  | "rows", [[13]] => return true
  | "closed", [] => return false
  | _, _ => throw (.invalidProbe site)

structure Evidence where
  records : List ResourceTrace.Record
  moment : Fin records.length
  cursor : Nat
  due : Bool
  live : Bool

private abbrev Evidence.handles (e : Evidence) : HandleManagement Nat (Fin e.records.length) where
  release := ⟨ResourceTrace.history e.records, fun c t => c = e.cursor ∧ t = e.moment ∧ e.due = true,
    fun c t => (ResourceTrace.recordAt e.records t).correctRelease c = true⟩
  opened c t := ResourceTrace.recordAt e.records t = .openHandle c

abbrev Evidence.violation (e : Evidence) := DanglingDatabaseCursor e.handles
  (fun c t => c = e.cursor ∧ t = e.moment ∧ e.live = true) e.cursor e.moment

open scoped ResourceTrace in
instance (e : Evidence) : Decidable e.violation := by
  dsimp [Evidence.violation, DanglingDatabaseCursor, Evidence.handles, ImproperResourceRelease,
    ResourceHistory.AtOrBefore, ResourceTrace.history]
  infer_instance

def Receipt.approval (r : Receipt) (format sr rr : String) (a : Option Review) : Except Error Review := do
  if r.format != format then throw .wrongFormat
  let a ← CheckedInput.require .missingReview a
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  if r.sqliteSourceId.isEmpty || r.sqliteSourceId != a.sqliteSourceId then throw .differentEngine
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  return a

/-- The probes cover each actual cursor allocation in order and the same live connection.
The closed target is independently fixed by completed source control flow. -/
def Receipt.atReturn (r : Receipt) (a : Review) (due : Bool) (opened : List Nat)
    (queried : Nat) (closed : Option Nat) : Except Error Evidence := do
  if r.query != "SELECT 7" || r.probeQuery != "SELECT 13" then throw .differentQuery
  if r.rows != [[7]] || r.referenceRows != [[13]] then throw .differentRows
  if opened.length != r.observations.length then throw .incompleteInventory
  let states ← (opened.zip r.observations).mapM fun (site, p) => do
    let live ← p.isLive site
    if live != (closed != some site) then throw (.inconsistentClose site)
    return (site, live)
  let live ← CheckedInput.require .unknownAllocation (states.lookup a.allocation)
  let closes := closed.toList.map fun site => ResourceTrace.Record.closeHandle site true true
  let prior := opened.map ResourceTrace.Record.openHandle ++ [.useHandle queried] ++ closes
  return ⟨prior ++ [.observe], ⟨prior.length, by simp⟩, a.allocation, due, live⟩

end CWE.DatabaseCursorSource
