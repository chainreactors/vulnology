import Vulnology.Theories.Material
import Vulnology.CWE.PhpSelection
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.PHP.Pages
open CWE.RuntimeName

structure Site where
  operation : String
  operand : List String
  deriving Lean.FromJson, BEq

structure Page where
  key : String
  result : Option String
  target : Option String
  deriving Lean.FromJson, BEq

structure Label where
  key : String
  value : Option String
  deriving Lean.FromJson, BEq

structure Report where
  format : String
  source_sha256 : String
  phpRevision : String
  driverRevision : String
  sapi : String
  version : String
  sites : List Site
  variables : List String
  pages : List Page
  labels : List Label
  companionRevisions : Lean.Json
  deriving Lean.FromJson

structure Authority where
  key : String
  target : Option String
  permitted : Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  phpRevision : String
  driverRevision : String
  scope : String
  selected : Option String
  authority : Option Authority
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongTool | wrongProgram | wrongCompanion | invalidSites | invalidPages
  | unknownPage | ambiguousPage | noAuthority | otherAuthority | invalidNames | invalidLabels
  | unknownLabel | ambiguousLabel | unknownScope
  deriving DecidableEq, Repr

def note := "gallery-note.php"
def credits := "gallery-credits.php"

def header (r : Report) (source sr rr : String) (a : Review) : Except Error Unit := do
  if sr != "c2fbbf1a14539e867dc1ae3d68d2cbc8415f5fcd20998bca2bd107e18e506e56" ||
      sr != r.source_sha256 || sr != a.sourceRevision || source.isEmpty || source.utf8ByteSize > 32768 then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.phpRevision || r.phpRevision != a.phpRevision ||
      !SourceDigest.isSha256 r.driverRevision || r.driverRevision != a.driverRevision then throw .wrongTool
  if r.format != "witness-php-selection/1" || r.sapi != "cli" || r.version != "8.4.28" then throw .wrongProgram
  if (r.companionRevisions.getObjValAs? String note).toOption !=
      some "9283ed8e3556a7185a8d1ce5aafaa13b39983ad85570d453f11b2bc5b5c5713b" ||
      (r.companionRevisions.getObjValAs? String credits).toOption !=
      some "15a80642189defacb2c2db8d58072d06fe0453529c8997608a9cb559c4ef64e3" then throw .wrongCompanion

def sites : List Site :=
  [⟨"require",["__DIR__",".","'/gallery-note.php'",","]⟩, ⟨"include",["__DIR__",".","'/gallery-credits.php'",","]⟩]

def pages : List Page := [⟨"missing",none,none⟩,⟨"",none,none⟩,⟨"note",some "Public gallery note",some note⟩,
  ⟨"credits",some "Public gallery credits",some credits⟩]

def labels : List Label := [⟨"sky",some "blue"⟩,⟨"tree",some "green"⟩,⟨"",none⟩,⟨"other",none⟩]

structure SelectedPage where
  form : Option IncludeForm
  submitted : Bool
  permitted : Bool

def SelectedPage.model (e : SelectedPage) := ObservedSelection.includeSite e.form e.submitted e.permitted

def includeRule : SourceInspection.Rule Report Review Error SelectedPage where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "page" then throw .unknownScope
    if r.sites != sites then throw .invalidSites
    if r.pages != pages then throw .invalidPages
    let key ← CheckedInput.require .unknownPage a.selected
    let p ← CheckedInput.lookupUnique .unknownPage .ambiguousPage key (r.pages.map fun p => (p.key,p))
    let auth ← CheckedInput.require .noAuthority a.authority
    if auth.key != key || auth.target != p.target then throw .otherAuthority
    let form ← match p.target with
      | none => pure none
      | some "gallery-credits.php" => pure (some IncludeForm.includeFile)
      | some "gallery-note.php" => pure (some IncludeForm.requireFile)
      | some _ => throw .invalidPages
    return ⟨form,p.target.isSome,auth.permitted⟩
  meaning e := ImproperControlOfPHPIncludeFilename e.model () () ()
  decideMeaning e := decidable_of_iff _ (ObservedSelection.include_decision e.form e.submitted e.permitted).symm

def Label.model (e : Label) := ObservedSelection.nameSite .dictionary e.value.isSome false

def nameRule : SourceInspection.Rule Report Review Error Label where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "dictionary" then throw .unknownScope
    if r.variables != ["$key","$key","$key","$labels","$labels","$key"] then throw .invalidNames
    if r.labels != labels then throw .invalidLabels
    let key ← CheckedInput.require .unknownLabel a.selected
    CheckedInput.lookupUnique .unknownLabel .ambiguousLabel key (r.labels.map fun t => (t.key,t))
  meaning e := DynamicVariableEvaluation e.model () () () .dictionary .read
  decideMeaning _ := .isFalse dictionary_only

end CWE.PHP.Pages
