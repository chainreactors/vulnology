import Vulnology.Theories.Material
import Vulnology.CWE.DatabaseCursorObservation

namespace CWE.DatabaseCursorSource

structure Sites where
  primary : Nat
  spare : Nat
  query : Nat
  fetch : Nat
  guard : Nat
  target : Nat
  close : Nat
  done : Nat
  deriving Lean.FromJson

structure Report extends Receipt where
  sites : Sites
  usePrimary : Bool
  deriving Lean.FromJson

private def Sites.binds (s : Sites) (source entry : String) (entrySite : Nat) : Bool :=
  let between := PythonSource.codeBetween source
  SourceByteSpan.identifier source entrySite entry &&
    between 0 entrySite "def" &&
    between entrySite s.primary (entry ++ "(connection,query,cleanup,use_primary):") &&
    between s.primary s.spare "primary=connection.cursor()" &&
    between s.spare s.query "spare=connection.cursor()" &&
    between s.query s.fetch "primary.execute(query)" &&
    between s.fetch s.guard "rows=primary.fetchall()" &&
    between s.guard s.target "ifcleanup:" &&
    between s.target s.close "target=primaryifuse_primaryelsespare" &&
    between s.close s.done "target.close()" &&
    PythonSource.codeToEnd source s.done "returnprimary,spare,rows" &&
    [(s.primary, "primary"), (s.spare, "spare"), (s.query, "primary"), (s.fetch, "rows"),
     (s.guard, "if"), (s.target, "target"), (s.close, "target"), (s.done, "return")].all
      fun (site, name) => SourceByteSpan.identifier source site name

def inspect (r : Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let a ← r.approval "witness-python-database-cursor/1" sr rr a
  let s := r.sites
  if !s.binds source r.entry r.entrySite then throw .invalidSource
  if a.boundary != s.done then throw .differentBoundary
  if a.allocation != s.primary && a.allocation != s.spare then throw .unknownAllocation
  let due ← CheckedInput.require .unknownDeadline a.closeDue
  let closePath := if r.cleanup then [s.target, s.close] else []
  if r.trace != [s.primary, s.spare, s.query, s.fetch, s.guard] ++ closePath ++ [s.done] then throw .differentTrace
  let target := if r.usePrimary then s.primary else s.spare
  r.atReturn a due [s.primary, s.spare] s.primary (if r.cleanup then some target else none)

def assess (r source sr rr a) := (inspect r source sr rr a).map fun e => decide e.violation

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.DatabaseCursorSource
