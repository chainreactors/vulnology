import Vulnology.Theories.Material
import Vulnology.CWE.PhpInput
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.PHP.Gallery

structure Presentation where
  collection : String
  palette : String
  deriving Lean.FromJson, BEq

structure Input where
  channel : String
  offered : Option String
  other : Option String
  deriving Lean.FromJson, BEq

structure Trial extends Input where
  before : Presentation
  after : Presentation
  deriving Lean.FromJson

structure Metadata where
  kind : String
  name : Option String
  deriving Lean.FromJson, BEq

structure Toolchain where
  phpRevision : String
  driverRevision : String
  deriving Lean.FromJson

structure Report extends Toolchain where
  format : String
  source_sha256 : String
  sapi : String
  version : String
  tokens : List String
  trials : List Trial
  uploads : List Metadata
  deriving Lean.FromJson

structure Authorization extends Input where
  target : String
  permitted : Bool
  deriving Lean.FromJson

structure Review extends Toolchain where
  sourceRevision : String
  reportRevision : String
  scope : String
  selected : Option Input
  target : Option String
  authority : Option Authorization
  metadata : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongTool | unsupportedProgram | unknownScope | wrongTokens
  | invalidTrials | unknownTrial | ambiguousTrial | unknownTarget | unknownAuthority | differentAuthority
  | invalidUploads | unknownUpload | ambiguousUpload
  deriving DecidableEq, Repr

/-- PHP's own tokenizer in parse mode emits these significant tokens. -/
def tokens : List String :=
  ["declare", "(", "strict_types", "=", "1", ")", ";", "function", "galleryPresentation", "(", ")",
   ":", "array", "{", "$choice", "=", "$_GET", "[", "'palette'", "]", "??", "$_COOKIE", "[",
   "'palette'", "]", "??", "null", ";", "$palette", "=", "match", "(", "$choice", ")", "{", "'warm'",
   "=>", "'warm'", ",", "'cool'", "=>", "'cool'", ",", "default", "=>", "'plain'", ",", "}", ";",
   "return", "[", "'collection'", "=>", "'birds'", ",", "'palette'", "=>", "$palette", "]", ";", "}",
   "function", "galleryUploadName", "(", ")", ":", "?", "string", "{", "$name", "=", "$_FILES", "[",
   "'sample'", "]", "[", "'name'", "]", "??", "null", ";", "return", "is_string", "(", "$name", ")",
   "?", "$name", ":", "null", ";", "}"]

def header (r : Report) (source sr rr : String) (a : Review) : Except Error Unit := do
  if sr != "e3a4ba00e7f045c03afd671a87b6d44b72d6c3a30289d38075cb2deec07d2da4" ||
      sr != r.source_sha256 || sr != a.sourceRevision || source.isEmpty || source.utf8ByteSize > 32768 then
    throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.phpRevision || r.phpRevision != a.phpRevision ||
      !SourceDigest.isSha256 r.driverRevision || r.driverRevision != a.driverRevision then throw .wrongTool
  if r.format != "witness-php-gallery/1" || r.sapi != "cli" || r.version != "8.4.28" then throw .unsupportedProgram
  if r.tokens != tokens then throw .wrongTokens

def inputs : List Input :=
  ["query","cookie"].flatMap fun c =>
    [none,some "warm",some "cool",some "unlisted"].flatMap fun v =>
      [none,some "warm",some "cool"].map fun o => ⟨c,v,o⟩

def render (query cookie : Option String) : Presentation :=
  let palette := match query <|> cookie with
    | some "warm" => "warm" | some "cool" => "cool" | _ => "plain"
  ⟨"birds",palette⟩

def Input.result (i : Input) (selected : Option String) : Presentation :=
  if i.channel == "query" then render selected i.other else render i.other selected

structure VariableEvidence where
  offered : Option String
  before : String
  after : String
  permitted : Bool

def VariableEvidence.model (e : VariableEvidence) : Variable Unit String where
  original := e.before
  feasible _ := True
  external _ := True
  supplied _ := e.offered
  without _ := some e.before
  committed _ := some e.after
  permitted _ _ := e.permitted = true

theorem VariableEvidence.decision (e : VariableEvidence) : PHPExternalVariableModification e.model ↔
    e.offered = some e.after ∧ e.after ≠ e.before ∧ e.permitted = false := by
  simp [PHPExternalVariableModification, Variable.Change, VariableEvidence.model]
  constructor
  · rintro ⟨⟨v,offered,equal,ne⟩,denied⟩
    exact ⟨equal ▸ offered,equal ▸ ne,denied⟩
  · rintro ⟨offered,ne,denied⟩
    exact ⟨⟨e.after,offered,rfl,ne⟩,denied⟩

def variableRule : SourceInspection.Rule Report Review Error VariableEvidence where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "variable" then throw .unknownScope
    let keys := r.trials.map Trial.toInput
    -- The driver emits the Cartesian product in this order, exactly once.
    if keys != inputs ||
        !r.trials.all (fun t => t.before == t.toInput.result none && t.after == t.toInput.result t.offered) then
      throw .invalidTrials
    let i ← CheckedInput.require .unknownTrial a.selected
    let t ← CheckedInput.lookupUnique .unknownTrial .ambiguousTrial i (r.trials.map fun t => (t.toInput,t))
    let target ← CheckedInput.require .unknownTarget a.target
    let project : Presentation → String ← match target with
      | "collection" => pure Presentation.collection | "palette" => pure Presentation.palette | _ => throw .unknownTarget
    let auth ← CheckedInput.require .unknownAuthority a.authority
    if auth.toInput != i || auth.target != target then throw .differentAuthority
    return ⟨i.offered,project t.before,project t.after,auth.permitted⟩
  meaning e := PHPExternalVariableModification e.model
  decideMeaning e := decidable_of_iff _ e.decision.symm

def metadataCases : List Metadata :=
  [⟨"absent",none⟩,⟨"empty",none⟩,⟨"label",some "gallery.txt"⟩,⟨"other-field",none⟩,⟨"non-string",none⟩]

def Metadata.binding (e : Metadata) (s : Slot) : Option Binding :=
  if s == .name && (e.kind == "label" || e.kind == "non-string") then some (.filesEntry "sample" .name) else none

def Metadata.model (e : Metadata) : Upload Unit where
  processing _ f := f = "sample"
  read _ _ := e.binding

theorem Metadata.named (e : Metadata) : ¬ IncompleteIdentificationOfUploadedFileVariables e.model () "sample" := by
  apply named_files_only
  intro s
  cases s <;> simp [Metadata.model, Metadata.binding]
  intro _
  exact Classical.em _ |>.symm

def metadataRule : SourceInspection.Rule Report Review Error Metadata where
  inspect r source sr rr a := do
    header r source sr rr a
    if a.scope != "metadata" then throw .unknownScope
    if r.uploads != metadataCases then throw .invalidUploads
    let kind ← CheckedInput.require .unknownUpload a.metadata
    CheckedInput.lookupUnique .unknownUpload .ambiguousUpload kind (r.uploads.map fun t => (t.kind,t))
  meaning e := IncompleteIdentificationOfUploadedFileVariables e.model () "sample"
  decideMeaning e := .isFalse e.named

end CWE.PHP.Gallery
