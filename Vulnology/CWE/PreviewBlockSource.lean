import Vulnology.Theories.Material
import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.ResourceTrace
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.CheckedAssessment

namespace CWE.PreviewBlock
open ResourceTrace

structure Sites where
  allocate : Nat
  write : Nat
  finish : Nat
  before : Nat
  guard : Nat
  release : Nat
  after : Nat
  deriving Lean.FromJson

inductive Destination where | free | quarantine
  deriving DecidableEq, Lean.FromJson

structure Mark where
  site : Nat
  slot : Nat
  value : Nat
  deriving Lean.FromJson

structure Probe where
  site : Nat
  slot : Nat
  returned : List Nat
  reallocated : List Nat
  exhausted : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sites : Sites
  capacity : Nat
  cleanup : Bool
  destination : Destination
  marks : List Mark
  observations : List Probe
  trace : List Nat
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  allocationSite : Nat
  endSite : Option Nat
  observeSite : Nat
  releaseDue : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingReview | differentSource | differentReport | differentScope
  | differentAllocation | unknownEnd | differentEnd | unknownDeadline | invalidSource | differentTrace
  | invalidCapacity | invalidMarker | invalidObservations | wrongProbe (site : Nat) | incompleteProbe (site : Nat)
  | differentPool (site : Nat) | differentReturn (site : Nat) | unknownObservation
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool :=
  let s := r.sites
  SourceByteSpan.identifier source r.entrySite r.entry &&
    PythonSource.codeBetween source 0 r.entrySite "def" &&
    PythonSource.codeBetween source r.entrySite s.allocate (r.entry ++ "(free,returned,finish,observe,cleanup):") &&
    PythonSource.codeBetween source s.allocate s.write "block=free.pop()" &&
    PythonSource.codeBetween source s.write s.finish "block[0]=7" &&
    PythonSource.codeBetween source s.finish s.before "finish(block)" &&
    PythonSource.codeBetween source s.before s.guard "observe(block)" &&
    PythonSource.codeBetween source s.guard s.release "ifcleanup:" &&
    PythonSource.codeBetween source s.release s.after "returned.append(block)" &&
    PythonSource.codeToEnd source s.after "observe(block)" &&
    [(s.allocate, "block"), (s.write, "block"), (s.finish, "finish"), (s.before, "observe"),
     (s.guard, "if"), (s.release, "returned"), (s.after, "observe")].all fun (i, name) =>
      SourceByteSpan.identifier source i name

private def Probe.check (p : Probe) (site slot : Nat) (returned : Bool) (bin : Destination) : Except Error Unit := do
  if p.site != site || p.slot != slot then throw (.wrongProbe site)
  if !p.exhausted then throw (.incompleteProbe site)
  let free := List.range (if returned && bin == .free then slot + 1 else slot)
  let returnedBin := match bin with | .free => free | .quarantine => if returned then [slot] else []
  if p.returned != returnedBin then throw (.differentReturn site)
  if p.reallocated != free.reverse then throw (.differentPool site)

structure Evidence where
  records : List Record
  moment : Fin records.length
  allocation : Nat
  slot : Nat
  due : Bool
  reallocated : List Nat

private abbrev Evidence.release (e : Evidence) : ResourceRelease Nat (Fin e.records.length) where
  history := history e.records
  releaseDue a t := a = e.allocation ∧ t = e.moment ∧ e.due = true
  correctRelease a t := (recordAt e.records t).correctRelease a = true

/-- The address is the physical slot in the bounded arena. The selected
allocation is identified by its single checkout occurrence in this invocation. -/
abbrev Evidence.memory (e : Evidence) := memoryManagement e.records e.release
  (fun a t => a = e.allocation ∧ t = e.moment ∧ e.slot ∈ e.reallocated)

abbrev Evidence.violation (e : Evidence) := MissingMemoryRelease e.memory e.allocation e.moment

private def allocated (a : Nat) (r : Record) : Bool :=
  match r with | .allocate id _ => id == a | _ => false

private theorem allocated_iff (a : Nat) (r : Record) :
    allocated a r = true ↔ ∃ address, r = .allocate a address := by
  cases r <;> simp [allocated]

private theorem violation_iff (e : Evidence) : e.violation ↔
    MissingResourceRelease e.release e.allocation e.moment ∧
    (∃ t, e.release.history.AtOrBefore t e.moment ∧ allocated e.allocation (recordAt e.records t) = true) ∧
    e.slot ∉ e.reallocated := by
  simp only [Evidence.violation, MissingMemoryRelease, Evidence.memory, memoryManagement, allocated_iff,
    eq_self, true_and]
  constructor
  · rintro ⟨missing, ⟨t, addr, order, alloc⟩, absent⟩
    exact ⟨missing, ⟨t, order, addr, alloc⟩, absent⟩
  · rintro ⟨missing, ⟨t, order, addr, alloc⟩, absent⟩
    exact ⟨missing, ⟨t, addr, order, alloc⟩, absent⟩

instance (e : Evidence) : Decidable e.violation :=
  decidable_of_iff _ (violation_iff e).symm

def inspect (r : Report) (source sr rr : String) (a : Option Review) : Except Error Evidence := do
  let review ← CheckedInput.require .missingReview a
  if r.format != "witness-python-preview-block/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  if !SourceDigest.isSha256 sr || sr != review.scope.revision || sr != r.source_sha256 then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != review.reportRevision then throw .differentReport
  if review.scope.language != "python" || review.scope.callable != r.entry then throw .differentScope
  if !r.matchesSource source then throw .invalidSource
  let s := r.sites
  if review.allocationSite != s.allocate then throw .differentAllocation
  let endSite ← CheckedInput.require .unknownEnd review.endSite
  if endSite != s.finish then throw .differentEnd
  let due ← CheckedInput.require .unknownDeadline review.releaseDue
  let afterGuard := if r.cleanup then [s.release, s.after] else [s.after]
  if r.trace != [s.allocate, s.write, s.finish, s.before, s.guard] ++ afterGuard then throw .differentTrace
  if r.capacity == 0 || r.capacity > 32 then throw .invalidCapacity
  let slot := r.capacity - 1
  let [mark] := r.marks | throw .invalidMarker
  if mark.site != s.finish || mark.slot != slot || mark.value != 7 then throw .invalidMarker
  let [before, after] := r.observations | throw .invalidObservations
  before.check s.before slot false r.destination
  after.check s.after slot r.cleanup r.destination
  let start : List Record := [.allocate s.allocate mark.slot, .reference s.allocate mark.slot, .endLifetime s.allocate]
  let (prefixRecords, probe) ←
    if review.observeSite == s.before then pure (start, before)
    else if review.observeSite == s.after then
      let release := if r.cleanup then [Record.free s.allocate mark.slot true true] else []
      pure (start ++ [.observe] ++ release, after)
    else throw .unknownObservation
  let records := prefixRecords ++ [Record.observe]
  return ⟨records, ⟨prefixRecords.length, by simp [records]⟩, s.allocate, mark.slot, due, probe.reallocated⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map (fun e => decide e.violation)

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.violation :=
  CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.violation :=
  CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔
    inspect r source sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.PreviewBlock
