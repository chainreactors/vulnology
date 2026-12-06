import Vulnology.Theories.Material
import Vulnology.CWE.MemberField
import Vulnology.CWE.MemberVisibility
import Vulnology.CWE.ClassDeclarationsSource
import Vulnology.Theories.CheckedInput

namespace CWE.Encapsulation.Source

open ClassRelations.Source (File ClassDeclaration MemberDeclaration)

structure Head where
  site : Nat
  start_byte : Nat
  modifiers : List SourceByteSpan
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  classes : List ClassDeclaration
  members : List MemberDeclaration
  heads : List Head
  deriving Lean.FromJson

structure Modifiers where
  visibility : Visibility
  isStatic : Bool
  isReadonly : Bool

structure Declared extends Modifiers where
  member : MemberDeclaration

/-- A TypeScript readonly modifier restricts reassignment through the typed declaration. -/
def Declared.field? (d : Declared) : Option (MemberField Nat) :=
  if d.member.kind == "field" then some ⟨d.member.owner, d.isStatic, d.isReadonly⟩ else none

inductive Error where
  | wrongFormat | wrongLanguage | wrongRevision | incompleteHeads
  | invalidClass (site : Nat) | invalidMember (site : Nat) | invalidHead (site : Nat)
  | invalidModifier (site : Nat) | conflictingAccess (site : Nat)
  | duplicateMember (site : Nat)
  | missingApproval | wrongApprovalScope | differentReport | unknownMember (owner site : Nat)
  | missingAllowed | missingDisclosure | unsupportedDisclosure (site : Nat)
  | notData (site : Nat) | missingCriticality | missingSecurityVisibility
  deriving DecidableEq

private inductive Trivia where | layout | blockComment | lineComment

private def lineEnd (c : Char) : Bool := c == '\n' || c == '\r' || c == '\u2028' || c == '\u2029'

/-- Check the entire gap so an omitted modifier cannot disappear between
two valid spans. Delimiters inside comments are interpreted in their mode. -/
private def trivia : Trivia → List Char → Bool
  | .layout, [] => true
  | .layout, '/' :: '*' :: cs => trivia .blockComment cs
  | .layout, '/' :: '/' :: cs => trivia .lineComment cs
  | .layout, c :: cs => (c.isWhitespace || lineEnd c) && trivia .layout cs
  | .blockComment, '*' :: '/' :: cs => trivia .layout cs
  | .blockComment, _ :: cs => trivia .blockComment cs
  | .lineComment, c :: cs => trivia (if lineEnd c then .layout else .lineComment) cs
  | _, [] => false

private def gap (source : String) (left right : Nat) : Bool :=
  ((SourceByteSpan.mk left right).read source).any (fun text => trivia .layout text.toList)

private def privateName (row : MemberDeclaration) : Bool := row.name.toList.head? == some '#'

private def nameBound (row : MemberDeclaration) (text : String) : Bool :=
  match row.name.toList with
  | '#' :: chars =>
    (SourceByteSpan.mk row.site (row.site + 1)).read text == some "#" &&
      SourceByteSpan.identifier text (row.site + 1) (String.mk chars)
  | _ => SourceByteSpan.identifier text row.site row.name

private def Head.read (head : Head) (row : MemberDeclaration) (file : File) :
    Except Error Modifiers := do
  if head.site != row.site || head.start_byte != (head.modifiers.head?.map (·.start_byte)).getD row.site then
    throw (.invalidHead row.site)
  let mut previous := head.start_byte
  let mut words : List String := []
  let mut access : Option Visibility := none
  for span in head.modifiers do
    if !(previous ≤ span.start_byte && span.start_byte < span.end_byte && span.end_byte ≤ row.site) ||
        !gap file.text previous span.start_byte then throw (.invalidHead row.site)
    let word ← CheckedInput.require (.invalidModifier span.start_byte) (span.read file.text)
    if !SourceByteSpan.identifier file.text span.start_byte word || words.contains word then
      throw (.invalidModifier span.start_byte)
    words := word :: words
    let marked ← match word with
      | "private" => pure (some Visibility.privateAccess)
      | "public" => pure (some Visibility.publicAccess)
      | "protected" => pure (some Visibility.protectedAccess)
      | "readonly" | "static" | "override" | "async" | "declare" => pure none
      | _ => throw (.invalidModifier span.start_byte)
    if let some value := marked then
      if access.isSome || privateName row then throw (.conflictingAccess row.site)
      access := some value
    previous := span.end_byte
  if !gap file.text previous row.site then throw (.invalidHead row.site)
  let actual := match access with
    | some v => v
    | none => if privateName row then .privateAccess else .publicAccess
  return ⟨actual, words.contains "static", words.contains "readonly"⟩

def Report.read (r : Report) (file : File) : Except Error (List Declared) := do
  if r.format != "witness-member-visibility-source/1" then throw .wrongFormat
  if r.language != "typescript" then throw .wrongLanguage
  if r.source_sha256 != file.revision then throw .wrongRevision
  (ClassRelations.Source.checkClasses r.classes file).mapError Error.invalidClass
  if r.members.length != r.heads.length then throw .incompleteHeads
  let mut previousEnd := 0
  let mut names : List (Nat × Bool × String) := []
  let mut declared := []
  for (member, head) in r.members.zip r.heads do
    let owner ← CheckedInput.require (.invalidMember member.site) (r.classes.find? (fun c => c.site == member.owner))
    if !member.insideOwner owner file || !nameBound member file.text then throw (.invalidMember member.site)
    if head.start_byte < previousEnd || head.start_byte ≤ owner.name_byte then throw (.invalidHead member.site)
    let modifiers ← head.read member file
    let key := (owner.site, modifiers.isStatic, member.name)
    if names.contains key then throw (.duplicateMember member.site)
    names := key :: names
    declared := ⟨modifiers, member⟩ :: declared
    previousEnd := member.end_byte
  return declared.reverse

def Declared.select (declarations : List Declared) (owner site : Nat) : Except Error Declared :=
  CheckedInput.require (.unknownMember owner site)
    (declarations.find? fun d => d.member.owner == owner && d.member.site == site)

end CWE.Encapsulation.Source
