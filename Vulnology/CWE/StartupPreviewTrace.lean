import Vulnology.Theories.Material
import Vulnology.Theories.PythonSourceSpan
import Vulnology.Theories.SourceDigest

namespace CWE.StartupPreview

inductive Field where | label | value
  deriving DecidableEq, Lean.FromJson

inductive Mode where | stop | label | value | both
  deriving DecidableEq, Lean.FromJson

def Mode.all : List Mode := [.stop, .label, .value, .both]

def Mode.spelling : Mode → String
  | .stop => "stop" | .label => "label" | .value => "value" | .both => "both"

def Mode.fields : Mode → List Field
  | .stop => [] | .label => [.label] | .value => [.value] | .both => [.label, .value]

structure Entry where
  field : Field
  text : String
  deriving DecidableEq, Lean.FromJson

inductive Outcome where
  | stopped
  | published (entries : List Entry)
  deriving DecidableEq, Lean.FromJson

structure Attempt where
  setting : Mode
  trace : List Nat
  notices : List Nat
  outcome : Outcome
  deriving DecidableEq, Lean.FromJson

structure Sites where
  initial : Nat
  guard : Nat
  notice : Nat
  stop : Nat
  change : Nat
  publish : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  renderer : String
  rendererSite : Nat
  sites : Sites
  normal : Mode
  acceptedVersion : Nat
  normalSpan : SourceByteSpan
  versionSpan : SourceByteSpan
  version : Nat
  label : String
  value : String
  actual : Attempt
  alternatives : List Attempt
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  entry : String
  renderer : String
  version : Nat
  setting : Mode
  label : String
  value : String
  deriving Lean.FromJson

structure Policy (Requirement : Type) extends Approval where
  requirement : Option Requirement
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReplay | differentInterpreter | differentFunction
  | differentInvocation | invalidSites | invalidConfiguration | wrongTrace | wrongNotice | wrongOutcome
  | incompleteAlternatives | missingPolicy | outsideStartup | unavailableSetting
  deriving DecidableEq

private def validSites (r : Report) (source : String) : Bool :=
  let s := r.sites
  let code := PythonSource.codeBetween source
  let branches := "notices.append(version)ifrecovery=="
  r.rendererSite < r.entrySite &&
    SourceByteSpan.identifier source r.rendererSite r.renderer && SourceByteSpan.identifier source r.entrySite r.entry &&
    code r.entrySite s.initial (r.entry ++ "(version,recovery,label,value,notices):") &&
    code s.initial r.normalSpan.start_byte "mode=" && code r.normalSpan.end_byte s.guard "" &&
    code s.guard r.versionSpan.start_byte "ifversion!=" && code r.versionSpan.end_byte s.notice ":" &&
    (code s.notice s.stop (branches ++ "\"stop\":") || code s.notice s.stop (branches ++ "'stop':")) &&
    code s.stop s.change "returnNone" && code s.change s.publish "mode=recovery" &&
    PythonSource.codeToEnd source s.publish ("return" ++ r.renderer ++ "(mode,label,value)") &&
    ([(s.initial, "mode"), (s.guard, "if"), (s.notice, "notices"), (s.stop, "return"),
       (s.change, "mode"), (s.publish, "return")].all fun (site, word) => SourceByteSpan.identifier source site word)

private def validConfiguration (r : Report) (source : String) : Bool :=
  let literal := r.normal.spelling
  r.normal != .stop && r.acceptedVersion ≤ 255 && r.version ≤ 255 &&
    r.versionSpan.read source == some (toString r.acceptedVersion) &&
    (r.normalSpan.read source).any fun text => text == "\"" ++ literal ++ "\"" || text == "'" ++ literal ++ "'"

def Report.failed (r : Report) := r.version != r.acceptedVersion

def Report.selected (r : Report) (setting : Mode) : Mode := if r.failed then setting else r.normal

private def checkAttempt (r : Report) (a : Attempt) : Except Error Mode := do
  let s := r.sites
  let mode := r.selected a.setting
  let branch := if r.failed then [s.notice, if a.setting == .stop then s.stop else s.change] else []
  let publish := if mode == .stop then [] else [s.publish, r.rendererSite]
  if a.trace != [s.initial, s.guard] ++ branch ++ publish then throw .wrongTrace
  if a.notices != (if r.failed then [r.version] else []) then throw .wrongNotice
  let entries := mode.fields.map fun field => Entry.mk field (match field with | .label => r.label | .value => r.value)
  if a.outcome != (if mode == .stop then .stopped else .published entries) then throw .wrongOutcome
  return mode

structure Observation where
  failed : Bool
  normal : Mode
  actual : Mode
  trials : List (Mode × Mode)

def inspect (r : Report) (source sr rr : String) (p : Approval) : Except Error Observation := do
  if r.format != "witness-python-startup-preview/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReplay
  if !SourceDigest.isSha256 p.interpreter || p.interpreter != r.python_sha256 then throw .differentInterpreter
  if r.entry != p.entry || r.renderer != p.renderer then throw .differentFunction
  if r.version != p.version || r.actual.setting != p.setting || r.label != p.label || r.value != p.value then
    throw .differentInvocation
  if !validSites r source then throw .invalidSites
  if !validConfiguration r source then throw .invalidConfiguration
  let actual ← checkAttempt r r.actual
  let settings := r.alternatives.map Attempt.setting
  if !settings.Nodup || !Mode.all.all settings.contains then throw .incompleteAlternatives
  let trials ← r.alternatives.mapM fun a => do return (a.setting, ← checkAttempt r a)
  return ⟨r.failed, r.normal, actual, trials⟩

end CWE.StartupPreview
