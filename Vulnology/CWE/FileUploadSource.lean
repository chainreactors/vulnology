import Vulnology.Theories.Material
import Vulnology.CWE.FileUpload
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan

namespace CWE.FileUpload.Source

structure Sample where
  name : String
  body : String
  deriving Lean.FromJson, BEq, DecidableEq

structure Display where
  body : String
  value : String
  deriving Lean.FromJson, BEq, DecidableEq

structure Run extends Sample where
  media : String
  trace : List Nat
  stored : List String
  probe : Option String
  action : Option String
  rendered : List Display
  deriving Lean.FromJson

structure Selectors where
  by_name : SourceByteSpan
  by_extension : SourceByteSpan
  by_content : SourceByteSpan
  deriving Lean.FromJson

inductive Selector where | name | extension | content deriving DecidableEq, Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  sqliteVersion : String
  entry : String
  entrySite : Nat
  selectSite : Nat
  selectors : Selectors
  selector : Selector
  retain : Bool
  automatic : Bool
  trials : List Run
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  pythonRevision : String
  sqliteVersion : String
  environment : Option String
  selector : Selector
  retain : Bool
  automatic : Bool
  externalFile : Option Bool
  externalName : Option Bool
  selected : Option Sample
  peer : Option Sample
  classification : Option String
  classifiedBody : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | differentLayout | differentPolicy
  | unknownEnvironment | differentEnvironment | unknownExternalFile | unknownExternalName | differentTrials
  | differentAttachment | differentAction | differentTrace | differentStorage | differentProbe | differentProcessing
  | missingSample | unknownSample | duplicateSample | differentContent | sameName | unknownRisk | differentClassification
  deriving DecidableEq

private def blue := "{\"color\":\"blue\"}"
private def other := "[\"blue\"]"
private def names := ["caption.card","swatch.card","swatch.label"]

private def Selector.action (s : Selector) (n : String) : String :=
  match s with
  | .name => if n == "caption.card" then "caption" else "chip"
  | .extension => if n == "swatch.label" then "caption" else "chip"
  | .content => "chip"

private def validateRun (r : Report) (t : Run) : Except Error Unit := do
  if t.media != "application/octet-stream" then throw .differentAttachment
  let admitted := t.body == blue
  let action := r.selector.action t.name
  if t.action != (if admitted then some action else none) then throw .differentAction
  if t.trace != (if admitted then [r.selectSite] else []) then throw .differentTrace
  if t.stored != (if admitted && r.retain then [t.body] else []) then throw .differentStorage
  if t.probe != (if admitted then some "#0000ff" else none) then throw .differentProbe
  let display : Display := ⟨t.body,if action == "caption" then "Blue" else "#0000ff"⟩
  if t.rendered != (if admitted && r.automatic then [display] else []) then throw .differentProcessing

private def atSite (src : String) (site : Nat) (text : String) :=
  (SourceByteSpan.mk site (site + text.utf8ByteSize)).read src == some text

private def validate (r : Report) (src sr rr : String) (a : Review) : Except Error Unit := do
  if r.format != "witness-python-color-file-intake/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope != ⟨"python",sr,"receive"⟩ then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || a.pythonRevision != r.python_sha256 ||
      r.sqliteVersion.isEmpty || a.sqliteVersion != r.sqliteVersion then throw .differentRuntime
  if r.entry != a.scope.callable || !atSite src r.entrySite "receive(name, wire, decode, save, render, select, retain, automatic):" ||
      !atSite src r.selectSite "select(name, card)" ||
      r.selectors.by_name.read src != some "name == \"caption.card\"" ||
      r.selectors.by_extension.read src != some "name.endswith(\".label\")" ||
      r.selectors.by_content.read src != some "card[\"color\"] == \"blue\"" then throw .differentLayout
  if r.selector != a.selector || r.retain != a.retain || r.automatic != a.automatic then throw .differentPolicy
  let environment ← CheckedInput.require .unknownEnvironment a.environment
  if environment != "local-color-display" then throw .differentEnvironment
  if r.trials.map Run.toSample != [blue,other].flatMap (fun body => names.map fun n => Sample.mk n body) then
    throw .differentTrials
  r.trials.forM (validateRun r)

private def findRun (r : Report) (sample : Option Sample) : Except Error Run := do
  let key ← CheckedInput.require .missingSample sample
  CheckedInput.lookupUnique .unknownSample .duplicateSample key (r.trials.map fun t => (t.toSample,t))

private def bindRun (r : Report) (src sr rr : String) (a : Review) : Except Error Run := do
  validate r src sr rr a
  findRun r a.selected

def namingRule : SourceInspection.Rule Report Review Error Pair where
  inspect r src sr rr a := do
    let t ← bindRun r src sr rr a
    let otherRun ← findRun r a.peer
    if t.body != otherRun.body then throw .differentContent
    if t.name == otherRun.name then throw .sameName
    let externalFile ← CheckedInput.require .unknownExternalFile a.externalFile
    let canVary ← CheckedInput.require .unknownExternalName a.externalName
    return ⟨externalFile && (t.action.isSome || otherRun.action.isSome),canVary,t.action,otherRun.action⟩
  meaning := Pair.relies
  decideMeaning _ := inferInstance

def intakeRule : SourceInspection.Rule Report Review Error Assessment where
  inspect r src sr rr a := do
    let t ← bindRun r src sr rr a
    let outside ← CheckedInput.require .unknownExternalFile a.externalFile
    let admitted := outside && t.action.isSome
    let risk ← match a.classification, a.classifiedBody with
      | none, none =>
        if admitted && r.automatic then throw .unknownRisk
        else pure none
      | some "public-color-data", some body =>
        if body != t.body || body != blue || t.probe != some "#0000ff" then throw .differentClassification
        else pure (some false)
      | _, _ => throw .differentClassification
    return ⟨admitted,r.automatic,risk⟩
  meaning := Assessment.possible
  decideMeaning _ := inferInstance

/-- Read-back, renderability and product execution are independently observed. -/
def storedPendingRule : SourceInspection.Rule Report Review Error Run where
  inspect := bindRun
  meaning t := t.stored = [t.body] ∧ t.probe.isSome = true ∧ t.rendered = []
  decideMeaning _ := inferInstance

end CWE.FileUpload.Source
