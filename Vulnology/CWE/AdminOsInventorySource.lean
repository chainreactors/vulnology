import Vulnology.Theories.Material
import Vulnology.CWE.AdminOsInventory
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.AdminInventory.Replay

structure Trial where
  phase : String
  actual : List String
  shown : List String
  lookups : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  resource : String
  lookupSite : Nat
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  scope : String
  resource : String
  osPhase : String
  presentationPhase : String
  administrative : Option Bool
  relevant : Option Bool
  requireCurrentCopy : Option Bool := none
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentInterpreter | wrongSite
  | unobservedDeployment | differentResource | invalidHistory | invalidObservation
  | differentSnapshot | unknownSnapshot | unknownRole | unknownRelevance | unknownAgreement
  deriving DecidableEq

def selectTrial (r : Report) (source sr rr : String) (a : Review) : Except Error Trial := do
  if r.format != "witness-python-admin-inventory/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || sr != a.sourceRevision || sr != r.source_sha256 then throw .differentSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || r.python_sha256 != a.interpreter then throw .differentInterpreter
  if !SourceByteSpan.identifier source r.lookupSite "listing" then throw .wrongSite
  if a.scope != "isolated-gallery-directory" then throw .unobservedDeployment
  if r.resource != "gallery.note" || a.resource != r.resource then throw .differentResource
  let [initial, cached, refreshed] := r.trials | throw .invalidHistory
  if r.trials.map Trial.phase != ["empty","cached","refreshed"] ||
      r.trials.map Trial.lookups != [1,0,1] then throw .invalidHistory
  if initial.actual != [] || initial.shown != initial.actual || cached.actual != [r.resource] ||
      refreshed.actual != cached.actual || cached.shown != initial.shown ||
      refreshed.shown != refreshed.actual then throw .invalidObservation
  if a.osPhase != a.presentationPhase then throw .differentSnapshot
  CheckedInput.lookupUnique .unknownSnapshot .invalidHistory a.osPhase
    (r.trials.map fun t => (t.phase,t))

def Trial.identity (names : List String) (resource : String) : Option String :=
  if names.contains resource then some resource else none

def resolve (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  let selected ← selectTrial r source sr rr a
  let admin ← CheckedInput.require .unknownRole a.administrative
  let relevant ← CheckedInput.require .unknownRelevance a.relevant
  return ⟨admin, relevant, Trial.identity selected.actual a.resource, some (Trial.identity selected.shown a.resource)⟩

def rule : SourceInspection.Rule Report Review Error Assessment where
  inspect := resolve
  meaning a := InconsistentAdministrativeOperatingSystemView a.model ()
  decideMeaning a := decidable_of_iff _ a.checked.symm

structure CacheObservation where
  required : Bool
  retained : Bool
  actual : List String
  shown : List String

def CacheObservation.comparison (o : CacheObservation) : SharedState.Comparison Unit Bool Unit (List String) :=
  SharedState.pair (fun _ => o.required = true ∧ o.retained = true)
    (fun _ => some o.actual) (fun _ => some o.shown)

theorem CacheObservation.finding_iff (o : CacheObservation) :
    InconsistentSharedState o.comparison () ↔ o.required = true ∧ o.retained = true ∧ o.actual ≠ o.shown := by
  unfold comparison
  rw [SharedState.pair_iff]
  simp [and_assoc]

def cacheRule : SourceInspection.Rule Report Review Error CacheObservation where
  inspect r source sr rr a := do
    let trial ← selectTrial r source sr rr a
    let required ← CheckedInput.require .unknownAgreement a.requireCurrentCopy
    return ⟨required, trial.lookups == 0, trial.actual, trial.shown⟩
  meaning o := InconsistentSharedState o.comparison ()
  decideMeaning o := decidable_of_iff _ o.finding_iff.symm

end CWE.AdminInventory.Replay
