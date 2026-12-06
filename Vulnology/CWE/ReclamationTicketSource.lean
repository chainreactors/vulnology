import Vulnology.Theories.Material
import Vulnology.CWE.AllocatedResourceReference
import Vulnology.CWE.ResourceTrace
import Vulnology.Theories.CheckedAssessment
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.PythonSourceSpan

namespace CWE.ReferenceReclamation.Python
open ResourceTrace
open scoped ResourceTrace

structure Sites where
  issue : Nat
  keep : Nat
  copy : Nat
  alias : Nat
  move : Nat
  handoff : Nat
  clear : Nat
  drop : Nat
  done : Nat
  deriving Lean.FromJson

inductive Mode where | ticket | automatic | suspended
  deriving DecidableEq, Lean.FromJson

structure Probe where
  supplied : List Nat
  returnedSlots : Nat
  sameBlock : Bool
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sites : Sites
  mode : Mode
  copy : Bool
  move : Bool
  clear : Bool
  allocations : List Nat
  trace : List Nat
  current : List Nat
  delegate : List Nat
  probes : List Probe
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  allocationSite : Nat
  observationSite : Nat
  ownersComplete : Option Bool
  reclamationDue : Option Bool
  retentionRequired : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | unknownInterpreter | differentSource | differentReport | differentScope | invalidSource
  | wrongAllocation | wrongObservation | unknownOwners | incompleteOwners | unknownDuty | conflictingDuty | differentTrace
  | differentOwners | missingProbes | differentProbeInputs | differentProbeResult
  deriving DecidableEq

private def Report.matchesSource (r : Report) (source : String) : Bool :=
  let s := r.sites
  let segments := [(0, r.entrySite, "def"), (r.entrySite, s.issue, r.entry ++ "(issue,current,delegate,copy,move,clear):"),
    (s.issue, s.keep, "ticket=issue()"), (s.keep, s.copy, "current.append(ticket)"), (s.copy, s.alias, "ifcopy:"),
    (s.alias, s.move, "delegate.append(ticket)"), (s.move, s.handoff, "ifmove:"), (s.handoff, s.clear, "delegate.append(current.pop())"),
    (s.clear, s.drop, "ifclear:"), (s.drop, s.done, "current.clear()")]
  segments.all (fun (i, j, code) => PythonSource.codeBetween source i j code) &&
    PythonSource.codeToEnd source s.done "returnNone" &&
    [(r.entrySite, r.entry), (s.issue, "ticket"), (s.keep, "current"), (s.copy, "if"), (s.alias, "delegate"),
     (s.move, "if"), (s.handoff, "delegate"), (s.clear, "if"), (s.drop, "current"), (s.done, "return")].all
      (fun (i, token) => SourceByteSpan.identifier source i token)

private def Probe.check (p : Probe) (roots : List Nat) (mode : Mode) : Except Error Unit := do
  if p.supplied != roots then throw .differentProbeInputs
  let accepted := mode == .automatic || (mode == .ticket && !roots.isEmpty)
  if p.returnedSlots != (if accepted then 1 else 0) || p.sameBlock != accepted then throw .differentProbeResult

structure Evidence where
  allocation : Nat
  maintained : List Nat
  retain : Bool
  available : Bool
  restored : Bool

abbrev Evidence.records (e : Evidence) : List Record := [.allocate e.allocation 0, .observe]
abbrev Evidence.moment (e : Evidence) : Fin e.records.length := ⟨1, by simp [Evidence.records]⟩
abbrev Evidence.model (e : Evidence) : ReferenceReclamation Nat (Fin e.records.length) (Fin 1) where
  history := ResourceTrace.history e.records
  retentionRequired r t := r = e.allocation ∧ t = e.moment ∧ e.retain = true
  identifies _ r := r = e.allocation
  maintained _ t := t = e.moment ∧ e.allocation ∈ e.maintained
  reclaimable r t restored := r = e.allocation ∧ t = e.moment ∧
    (if restored.isSome then e.restored else e.available) = true

abbrev Evidence.meaning (e : Evidence) := MissingReferenceToActiveAllocatedResource e.model e.allocation e.moment

instance (e : Evidence) : Decidable e.meaning := by
  dsimp [Evidence.meaning, MissingReferenceToActiveAllocatedResource, Evidence.model, ResourceHistory.AtOrBefore, history]
  infer_instance

/-- A currently due release entails a retention obligation. A future deadline
alone says nothing about whether reclaimability must be preserved now. -/
def Review.retentionDuty (a : Review) : Except Error Bool := do
  match a.retentionRequired, a.reclamationDue with
  | some false, some true => throw .conflictingDuty
  | some retained, _ => return retained
  | none, some true => return true
  | none, _ => throw .unknownDuty

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-python-reclamation-ticket/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .unknownInterpreter
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if !r.matchesSource source then throw .invalidSource
  let s := r.sites
  if a.allocationSite != s.issue || r.allocations != [s.issue] then throw .wrongAllocation
  if a.observationSite != s.done then throw .wrongObservation
  if !(← CheckedInput.require .unknownOwners a.ownersComplete) then throw .incompleteOwners
  let retain ← a.retentionDuty
  let conditional (b : Bool) (i : Nat) := if b then [i] else []
  let steps := [s.issue, s.keep, s.copy] ++ conditional r.copy s.alias ++ [s.move] ++ conditional r.move s.handoff ++
    [s.clear] ++ conditional r.clear s.drop ++ [s.done]
  if r.trace != steps then throw .differentTrace
  let current := conditional (!r.move && !r.clear) s.issue
  let delegate := conditional r.copy s.issue ++ conditional r.move s.issue
  if current != r.current || delegate != r.delegate then throw .differentOwners
  let [actual, restored] := r.probes | throw .missingProbes
  let paths := current ++ delegate
  actual.check paths r.mode
  restored.check (paths ++ [s.issue]) r.mode
  return ⟨s.issue, paths, retain, actual.sameBlock, restored.sameBlock⟩

def assess (r source sr rr a) := (inspect r source sr rr a).map (fun e => decide e.meaning)

theorem positive_iff (r source sr rr a) : assess r source sr rr a = .ok true ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ e.meaning := CheckedAssessment.positive_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem negative_iff (r source sr rr a) : assess r source sr rr a = .ok false ↔
    ∃ e, inspect r source sr rr a = .ok e ∧ ¬ e.meaning := CheckedAssessment.negative_iff _ _ _ (fun _ => decide_eq_true_iff)

theorem error_iff (r source sr rr a reason) : assess r source sr rr a = .error reason ↔ inspect r source sr rr a = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.ReferenceReclamation.Python
