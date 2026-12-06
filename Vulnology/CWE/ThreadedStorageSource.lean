import Vulnology.Theories.Material
import Vulnology.CWE.CWE1058ThreadedStorage
import Vulnology.Theories.LocalUseSource
import Vulnology.Theories.DistinctValues
import Vulnology.Theories.CheckedAssessment

namespace CWE.CallableStorage.Source

structure Report extends LocalUseSource.Report where
  duration : String
  deriving Lean.FromJson

structure Access where
  thread : Nat
  site : Nat
  deriving Lean.FromJson

/-- The contract enumerates every permitted unordered pair of access sites
for this declaration and these threads. An absent list means unknown. -/
structure Schedule where
  contract : String
  threads : List Nat
  overlappingAccesses : Option (List (Access × Access))
  deriving Lean.FromJson

structure Approval where
  scope : SourcePolicy.Scope
  site : Nat
  reportSha256 : String
  schedule : Option Schedule
  deriving Lean.FromJson

inductive Failure where
  | source (reason : SourceOperands.Error)
  | wrongFormat | unknownStorage | missingApproval | wrongScope | wrongLocal | differentReport
  | unknownSchedule | incompleteSchedule | invalidRoster | unknownAccesses | invalidAccessPair
  deriving DecidableEq

structure Evidence where
  owner : String
  site : Nat
  kind : StorableKind
  isFinal : Bool
  writeSite : Option Nat
  threads : List Nat
  accesses : List (Access × Access)

abbrev Evidence.includesWrite (e : Evidence) (pair : Access × Access) : Prop :=
  e.writeSite = some pair.1.site ∨ e.writeSite = some pair.2.site

def Evidence.model (e : Evidence) : CallableStorage String Nat where
  multithreaded := fun owner => owner = e.owner ∧ ∃ a ∈ e.threads, ∃ b ∈ e.threads, a ≠ b
  owns := fun owner slot => owner = e.owner ∧ slot = e.site
  kind := fun _ => e.kind
  isFinal := fun _ => e.isFinal
  unsafeUse := fun owner slot => owner = e.owner ∧ slot = e.site ∧ e.kind = .staticStorable ∧
    ∃ pair ∈ e.accesses, e.includesWrite pair

abbrev Evidence.meaning (e : Evidence) := UnsafeNonfinalStorableInMultithreadedCallable e.model e.owner e.site

def Evidence.violated (e : Evidence) : Bool :=
  DistinctValues.containsTwo e.threads && decide (e.kind = .staticStorable) && !e.isFinal &&
    e.accesses.any (fun pair => decide (e.includesWrite pair))

theorem Evidence.correct (e : Evidence) : e.violated = true ↔ e.meaning := by
  cases h : e.kind <;> simp [violated, meaning, UnsafeNonfinalStorableInMultithreadedCallable, model,
    DistinctValues.correct, h, List.any_eq_true, and_assoc]

def inspect (r : Report) (scope : SourcePolicy.Scope) (source digest : String) (site : Nat)
    (approval : Option Approval) : Except Failure Evidence := do
  if r.format != "witness-local-storage-source/1" then throw .wrongFormat
  (r.toReport.checkInventory scope source (fun parameter localType =>
    parameter == "long long" && (localType == parameter || localType == "const long long"))).mapError Failure.source
  let kind ← match r.duration with
    | "automatic" => pure StorableKind.other
    | "static" => pure StorableKind.staticStorable
    | _ => throw .unknownStorage
  let a ← CheckedInput.require .missingApproval approval
  if a.scope != scope then throw .wrongScope
  if a.site != site || site != r.local.site then throw .wrongLocal
  if a.reportSha256 != digest then throw .differentReport
  let schedule ← CheckedInput.require .unknownSchedule a.schedule
  if schedule.contract != "complete-permitted-local-access-pairs/1" then throw .incompleteSchedule
  if schedule.threads.isEmpty || !schedule.threads.Nodup then throw .invalidRoster
  let pairs ← CheckedInput.require .unknownAccesses schedule.overlappingAccesses
  let use ← CheckedInput.require (.source .missingSpan) r.use.span
  let writeSite := r.assignment.bind fun assignment => assignment.target.span.map (·.start_byte)
  let known := fun (a : Access) => schedule.threads.contains a.thread &&
    (a.site == use.start_byte || writeSite == some a.site)
  if !pairs.all (fun (a, b) => a.thread != b.thread && known a && known b) then throw .invalidAccessPair
  return ⟨scope.callable, site, kind, r.local.type == "const long long", writeSite, schedule.threads, pairs⟩

def assess (r scope source digest site approval) := (inspect r scope source digest site approval).map Evidence.violated

theorem positive_iff (r scope source digest site a) : assess r scope source digest site a = .ok true ↔
    ∃ e, inspect r scope source digest site a = .ok e ∧ e.meaning :=
  CheckedAssessment.positive_iff _ _ _ Evidence.correct

theorem negative_iff (r scope source digest site a) : assess r scope source digest site a = .ok false ↔
    ∃ e, inspect r scope source digest site a = .ok e ∧ ¬ e.meaning :=
  CheckedAssessment.negative_iff _ _ _ Evidence.correct

theorem error_iff (r scope source digest site a reason) : assess r scope source digest site a = .error reason ↔
    inspect r scope source digest site a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.CallableStorage.Source
