import Vulnology.Theories.Material
import Vulnology.CWE.VirtualSection
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ZipSection
open VirtualFileName PythonSource.FunctionReceipt

structure Trial where
  members : List String
  listedOnly : Bool
  before : List String
  atName : String
  «exists» : Bool
  directory : Bool
  sections : List String
  contents : Option (List String)

/-- The replay records null when it did not enumerate. A missing contents
field is an incomplete observation, never proof of an omitted access. -/
instance : Lean.FromJson Trial where
  fromJson? json := do
    let read := fun (key : String) => json.getObjVal? key
    return ⟨← Lean.fromJson? (← read "members"), ← Lean.fromJson? (← read "listedOnly"),
      ← Lean.fromJson? (← read "before"), ← Lean.fromJson? (← read "atName"),
      ← Lean.fromJson? (← read "exists"), ← Lean.fromJson? (← read "directory"),
      ← Lean.fromJson? (← read "sections"), ← Lean.fromJson? (← read "contents")⟩

structure Report extends Header where
  target : String
  archiveRevision : String
  pathRevision : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  interpreterRevision : String
  archiveRevision : String
  pathRevision : String
  members : List String
  listedOnly : Option Bool
  requirement : Option String
  intendedSection : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (cause : PythonSource.FunctionReceipt.Error) | differentSourceBody | differentRuntime
  | incompleteTrials | differentMembers | differentPath | differentExistence | differentType
  | differentCatalogue | differentContents | missingMode | unknownLayout | ambiguousLayout
  | unknownRequirement | unknownSphere
  deriving DecidableEq

private def target := "folio/"
private def layouts : List (List String) :=
  [["folio/page.txt"],["folio/","folio/page.txt"],["covers/page.txt"],["folio"],["folio/"]]

private def isSectionMember (name : String) := target.toList.isPrefixOf name.toList

private def check (r : Trial) : Except Error Unit := do
  if r.before != r.members then throw .differentMembers
  if r.atName != target then throw .differentPath
  if r.exists != r.members.any isSectionMember then throw .differentExistence
  if r.directory != (r.atName.toList.getLast? == some '/') then throw .differentType
  let publish := if r.listedOnly then r.before.contains target else r.exists && r.directory
  if r.sections != (if publish then [target] else []) then throw .differentCatalogue
  -- Each admitted layout only contains immediate children of this section.
  let children := r.members.filter fun n => n != target && isSectionMember n
  if r.contents != (if publish then some children else none) then throw .differentContents

private def sourceText := "def catalog(archive, path_type, name, listed_only):\n    members = archive.namelist()\n    section = path_type(archive, name)\n    exists = section.exists()\n    directory = section.is_dir()\n    publish = name in members if listed_only else exists and directory\n    sections = []\n    contents = None\n    if publish:\n        sections.append(name)\n        contents = [child.at for child in section.iterdir()]\n    return members, section.at, exists, directory, sections, contents\n"

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Section := do
  (r.toHeader.check "witness-python-zip-section/1" source sr rr a.toApproval).mapError Error.header
  if r.entry != "catalog" || r.parameters != ["archive","path_type","name","listed_only"] || source != sourceText then
    throw .differentSourceBody
  if !SourceDigest.isSha256 r.archiveRevision || !SourceDigest.isSha256 r.pathRevision ||
      a.interpreterRevision != r.python_sha256 || a.archiveRevision != r.archiveRevision || a.pathRevision != r.pathRevision then
    throw .differentRuntime
  if r.target != target then throw .differentPath
  let keys := layouts.flatMap fun names => [false,true].map fun selected => (names,selected)
  if r.trials.map (fun t => (t.members,t.listedOnly)) != keys then throw .incompleteTrials
  for t in r.trials do check t
  let selected ← CheckedInput.require .missingMode a.listedOnly
  let t ← CheckedInput.lookupUnique .unknownLayout .ambiguousLayout (a.members,selected)
    (r.trials.map fun t => ((t.members,t.listedOnly),t))
  let listed := t.before.contains target
  let required ← match a.requirement with
    | some "publish every browsable section" => pure (t.exists && t.directory)
    | some "publish only recorded sections" => pure listed
    | _ => throw .unknownRequirement
  return ⟨target,t.exists,t.directory,listed,t.sections.head?,if required then some target else none,t.contents.isSome⟩

def rule : SourceInspection.Rule Report Review Error Section where
  inspect := inspect
  meaning e := e.finding
  decideMeaning _ := inferInstance

/-- The sphere policy is consulted only for the independent parent judgment. -/
def comparison (crossed : Bool) : SourceInspection.Rule Report Review Error (Section × Bool) where
  inspect r source sr rr a := do
    return (← inspect r source sr rr a, ← CheckedInput.require .unknownSphere a.intendedSection)
  meaning pair := pair.1.finding ∧ (if crossed then IncorrectlyResolvedReference (pair.1.model pair.2).reference ()
    else ¬ IncorrectlyResolvedReference (pair.1.model pair.2).reference ())
  decideMeaning _ := by split <;> infer_instance

end CWE.ZipSection
