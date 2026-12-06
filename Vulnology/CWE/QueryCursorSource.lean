import Vulnology.Theories.Material
import Vulnology.CWE.DatabaseCursorObservation

namespace CWE.QueryCursorSource

open DatabaseCursorSource

structure Bindings where
  connection : String
  query : String
  cleanup : String
  cursor : String
  rows : String
  deriving Lean.FromJson

structure Sites where
  allocate : Nat
  query : Nat
  fetch : Nat
  guard : Nat
  close : Nat
  done : Nat
  deriving Lean.FromJson

structure Report extends Receipt where
  sites : Sites
  bindings : Bindings
  deriving Lean.FromJson

private def Report.binds (r : Report) (source : String) : Bool :=
  let s := r.sites
  let n := r.bindings
  let names := [n.connection, n.query, n.cleanup, n.cursor, n.rows]
  let between := PythonSource.codeBetween source
  names.Nodup && names.all (fun name => SourceByteSpan.identifier name 0 name) &&
    SourceByteSpan.identifier source r.entrySite r.entry && between 0 r.entrySite "def" &&
    between r.entrySite s.allocate (r.entry ++ "(" ++ String.intercalate "," [n.connection, n.query, n.cleanup] ++ "):") &&
    between s.allocate s.query (n.cursor ++ "=" ++ n.connection ++ ".cursor()") &&
    between s.query s.fetch (n.cursor ++ ".execute(" ++ n.query ++ ")") &&
    between s.fetch s.guard (n.rows ++ "=" ++ n.cursor ++ ".fetchall()") &&
    between s.guard s.close ("if" ++ n.cleanup ++ ":") &&
    between s.close s.done (n.cursor ++ ".close()") &&
    PythonSource.codeToEnd source s.done ("return" ++ n.cursor ++ "," ++ n.rows) &&
    [(s.allocate, n.cursor), (s.query, n.cursor), (s.fetch, n.rows), (s.guard, "if"),
     (s.close, n.cursor), (s.done, "return")].all fun (site, name) => SourceByteSpan.identifier source site name

def inspect (r : Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let a ← r.approval "witness-python-query-cursor/1" sr rr a
  if !r.binds source then throw .invalidSource
  let s := r.sites
  if a.boundary != s.done then throw .differentBoundary
  if a.allocation != s.allocate then throw .unknownAllocation
  let due ← CheckedInput.require .unknownDeadline a.closeDue
  let closePath := if r.cleanup then [s.close] else []
  if r.trace != [s.allocate, s.query, s.fetch, s.guard] ++ closePath ++ [s.done] then throw .differentTrace
  r.atReturn a due [s.allocate] s.allocate (if r.cleanup then some s.allocate else none)

def assess (r source sr rr a) := (inspect r source sr rr a).map fun e => decide e.violation

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.QueryCursorSource
