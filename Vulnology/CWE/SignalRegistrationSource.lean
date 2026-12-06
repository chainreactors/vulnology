import Vulnology.Theories.Material
import Vulnology.CWE.CWE831MultipleSignalHandler
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.SignalRegistrationSource

structure Handler where
  name : String
  site : Nat
  deriving Lean.FromJson

structure Call where
  signalName : String
  signalSite : Nat
  targetSite : Nat
  installedSite : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  handlers : List Handler
  entry : String
  entrySite : Nat
  calls : List Call
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  entry : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingApproval | differentSource | differentReport | differentInterpreter
  | differentEntry | invalidDefinitions | incompleteInstaller | unknownSignal | differentTarget
  | unknownHandler | ambiguousHandler
  deriving DecidableEq

open PythonSource (codeBetween codeToEnd)

private def checkDefinitions (r : Report) (source : String) : Bool := Id.run do
  let names := r.entry :: r.handlers.map Handler.name
  if r.handlers.isEmpty || r.handlers.length > 32 || !names.Nodup ||
      names.any (fun name => ["register", "signals", "__builtins__"].contains name) then return false
  let mut cursor := 0
  let mut expected := "def"
  for h in r.handlers do
    if !codeBetween source cursor h.site expected || !SourceByteSpan.identifier source h.site h.name then
      return false
    cursor := h.site + h.name.utf8ByteSize
    expected := "(signum,frame):passdef"
  return codeBetween source cursor r.entrySite expected && SourceByteSpan.identifier source r.entrySite r.entry

/-- The read-back declaration must spell the actual target of the same call.
Every call in the complete installer is consumed, including replacements. -/
private def checkCalls (r : Report) (source : String) : Except Error Unit := do
  if r.calls.isEmpty || r.calls.length > 64 then throw .incompleteInstaller
  let mut cursor := r.entrySite + r.entry.utf8ByteSize
  let mut preceding := "(register,signals):"
  for c in r.calls do
    if !(["SIGUSR1", "SIGUSR2"].contains c.signalName) then throw .unknownSignal
    if !codeBetween source cursor c.signalSite (preceding ++ "register(signals.") ||
        !SourceByteSpan.identifier source c.signalSite c.signalName then throw .incompleteInstaller
    let some target := r.handlers.find? (·.site == c.installedSite) | throw .differentTarget
    if !codeBetween source (c.signalSite + c.signalName.utf8ByteSize) c.targetSite "," ||
        !SourceByteSpan.identifier source c.targetSite target.name then throw .differentTarget
    cursor := c.targetSite + target.name.utf8ByteSize
    preceding := ")"
  if !codeToEnd source cursor ")" then throw .incompleteInstaller

structure Evidence where
  chosen : Nat
  definitions : List Nat
  registrations : List Call

def Evidence.signals (e : Evidence) (handler : Nat) :=
  (e.registrations.filter (·.installedSite == handler)).map Call.signalName

/-- Only the passive handlers in this admitted program and the associations
established by its straight-line installer are in scope. -/
def Evidence.model (e : Evidence) : SignalHandlerCode Nat String Empty Empty where
  inScope h := h ∈ e.definitions
  defined h := h ∈ e.definitions
  contains _ := Empty.elim
  calls := Empty.elim
  nonReentrantFunction := Empty.elim
  nonReentrantSequence := Empty.elim
  interruptionUnsafe := Empty.elim
  requiresAtMostOnce _ := Empty.elim
  canRepeat _ := Empty.elim
  associated h s := s ∈ e.signals h

def Evidence.multiple (e : Evidence) : Bool :=
  let signals := e.signals e.chosen
  e.definitions.contains e.chosen && signals.any (fun a => signals.any (fun b => decide (a ≠ b)))

theorem correct (e : Evidence) : e.multiple = true ↔ MultipleSignalsSameHandler e.model e.chosen := by
  simp only [Evidence.multiple, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    decide_eq_true_eq, MultipleSignalsSameHandler, Evidence.model]
  constructor
  · rintro ⟨known, a, ha, b, hb, ne⟩
    exact ⟨known, known, a, b, ne, ha, hb⟩
  · rintro ⟨known, _, a, b, ne, ha, hb⟩
    exact ⟨known, a, ha, b, hb, ne⟩

def inspect (r : Report) (source sr rr handler : String) (p : Option Approval) : Except Error Evidence := do
  if r.format != "witness-python-signal-registration/1" then throw .wrongFormat
  let a ← CheckedInput.require .missingApproval p
  if !SourceDigest.isSha256 sr || a.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 a.interpreter || r.python_sha256 != a.interpreter then throw .differentInterpreter
  if r.entry != a.entry then throw .differentEntry
  if !checkDefinitions r source then throw .invalidDefinitions
  checkCalls r source
  let site ← CheckedInput.lookupUnique .unknownHandler .ambiguousHandler handler
    (r.handlers.map fun h => (h.name, h.site))
  return ⟨site, r.handlers.map Handler.site, r.calls⟩

def assess (r source sr rr handler p) := (inspect r source sr rr handler p).map Evidence.multiple

theorem positive_iff (r source sr rr handler p) : assess r source sr rr handler p = .ok true ↔
    ∃ e, inspect r source sr rr handler p = .ok e ∧ MultipleSignalsSameHandler e.model e.chosen :=
  CheckedAssessment.positive_iff _ _ _ correct

theorem negative_iff (r source sr rr handler p) : assess r source sr rr handler p = .ok false ↔
    ∃ e, inspect r source sr rr handler p = .ok e ∧ ¬ MultipleSignalsSameHandler e.model e.chosen :=
  CheckedAssessment.negative_iff _ _ _ correct

theorem error_iff (r source sr rr handler p err) : assess r source sr rr handler p = .error err ↔
    inspect r source sr rr handler p = .error err := CheckedAssessment.error_iff _ _ _

end CWE.SignalRegistrationSource
