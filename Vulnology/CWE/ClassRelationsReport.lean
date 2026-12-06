import Vulnology.Theories.Material
import Vulnology.CWE.ClassRelations
import Vulnology.CWE.DirectInheritance
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ClassDeclarationsSource

namespace CWE.ClassRelations.Source

structure ReferenceInput where
  site : Nat
  name : String
  owner : Nat
  target_class : Nat
  target_member : Option Nat
  deriving Lean.FromJson

structure AccessInput where
  site : Nat
  method : Nat
  member : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  classes : List ClassDeclaration
  members : List MemberDeclaration
  references : List ReferenceInput
  accesses : List AccessInput
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (found : String)
  | unsupportedLanguage (found : String)
  | wrongRevision (found : String)
  | invalidClass (site : Nat)
  | invalidMember (site : Nat)
  | invalidReference (site : Nat)
  | invalidAccess (site : Nat)
  | unknownClass (name : String)
  | unknownMethod (owner name : String)
  deriving DecidableEq

structure Snapshot where
  hierarchy : DirectInheritance.Hierarchy Nat
  references : List (Reference Nat Nat)
  accesses : List (DataMemberAccess Nat Nat Nat Nat)

def Report.hierarchy (report : Report) : DirectInheritance.Hierarchy Nat :=
  ⟨report.classes.map (·.site), report.classes.filterMap fun row => row.base.map fun base => (row.site, base)⟩

def Report.read (report : Report) (file : File) : Except Error Snapshot := do
  if report.format != "witness-class-relations-source/1" then throw (.wrongFormat report.format)
  if report.language != "typescript" then throw (.unsupportedLanguage report.language)
  if report.source_sha256 != file.revision then throw (.wrongRevision report.source_sha256)
  (checkClasses report.classes file).mapError Error.invalidClass
  let mut previous : Option Nat := none
  let mut names : List (Nat × String) := []
  for row in report.members do
    let invalid := Error.invalidMember row.site
    let owner ← CheckedInput.require invalid (report.classes.find? fun parent => parent.site == row.owner)
    if previous.any (· ≥ row.site) || names.contains (row.owner, row.name) ||
        !SourceByteSpan.identifier file.text row.site row.name || !row.insideOwner owner file then throw invalid
    names := (row.owner, row.name) :: names
    previous := some row.site
  let mut references := []
  previous := none
  for row in report.references do
    let invalid := Error.invalidReference row.site
    let owner ← CheckedInput.require invalid (report.classes.find? fun parent => parent.site == row.owner)
    let target ← CheckedInput.require invalid (report.classes.find? fun parent => parent.site == row.target_class)
    if previous.any (· ≥ row.site) || !(owner.name_byte < row.site && row.site < owner.end_byte) ||
        !SourceByteSpan.identifier file.text row.site row.name then throw invalid
    match row.target_member with
    | none => if row.name != target.name then throw invalid
    | some member =>
      let declaration ← CheckedInput.require invalid (report.members.find? fun candidate => candidate.site == member)
      if declaration.owner != row.target_class || declaration.name != row.name then throw invalid
    references := ⟨row.owner, row.target_class, row.site⟩ :: references
    previous := some row.site
  let mut accesses := []
  previous := none
  for row in report.accesses do
    let invalid := Error.invalidAccess row.site
    let method ← CheckedInput.require invalid (report.members.find? fun candidate => candidate.site == row.method)
    let member ← CheckedInput.require invalid (report.members.find? fun candidate => candidate.site == row.member)
    let reference ← CheckedInput.require invalid (report.references.find? fun candidate => candidate.site == row.site)
    if previous.any (· ≥ row.site) || method.kind != "method" || member.kind != "field" ||
        !(method.site + method.name.utf8ByteSize ≤ row.site && row.site < method.end_byte) ||
        reference.owner != method.owner || reference.target_class != member.owner ||
        reference.target_member != some member.site then throw invalid
    accesses := ⟨method.owner, member.owner, method.site, member.site, row.site⟩ :: accesses
    previous := some row.site
  return ⟨report.hierarchy, references.reverse, accesses.reverse⟩

end CWE.ClassRelations.Source
