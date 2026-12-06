import Vulnology.Theories.Material
import Vulnology.Mod.NamingConventions
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceByteCursor

namespace CWE.Conventions.Naming.Source

structure File where
  scope : String
  language : String
  revision : String
  source : String

structure Entry where
  site : Nat
  name : String
  role : String
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  declarations : List Entry
  deriving Lean.FromJson

structure Policy where
  format : String
  scope : String
  language : String
  role : String
  spelling : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat (observed : String)
  | wrongScope (observed : String)
  | wrongLanguage (observed : String)
  | wrongRevision (observed : String)
  | unknownRole (observed : String)
  | unknownSpelling (observed : String)
  | tooManyDeclarations (count : Nat)
  | invalidNameAt (site : Nat)
  deriving DecidableEq

private def roleOf (role : String) : Except Error Role :=
  match role with
  | "callable" => pure .callable
  | "type" => pure .type
  | "binding" => pure .binding
  | _ => throw (.unknownRole role)

private def formatOf (name : String) : Except Error Format :=
  match name with
  | "lower-initial" => pure .lowerInitial
  | "upper-initial" => pure .upperInitial
  | "lower-snake" => pure .lowerSnake
  | "upper-snake" => pure .upperSnake
  | _ => throw (.unknownSpelling name)

private def supported (language : String) : Bool := language == "go" || language == "typescript"

def Policy.approved (policy : Policy) (file : File) : Except Error Standard := do
  if policy.format != "witness-naming-policy/1" then throw (.wrongFormat policy.format)
  if policy.scope.isEmpty || policy.scope != file.scope then throw (.wrongScope policy.scope)
  if !supported file.language || policy.language != file.language then throw (.wrongLanguage policy.language)
  return ⟨policy.scope, policy.language, ← roleOf policy.role, ← formatOf policy.spelling⟩

private def identifierStart (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_' || c == '$'

private def identifierContinuation (c : Char) : Bool := identifierStart c || ('0' ≤ c && c ≤ '9')

private def asciiIdentifier (name : List Char) : Bool :=
  match name with
  | [] => false
  | head :: tail => identifierStart head && tail.all identifierContinuation

def Report.bind (report : Report) (file : File) : Except Error Inventory := do
  if report.format != "witness-declaration-names-source/1" then throw (.wrongFormat report.format)
  if !supported file.language || report.language != file.language then throw (.wrongLanguage report.language)
  if report.source_sha256 != file.revision then throw (.wrongRevision report.source_sha256)
  if report.declarations.length > 256 then throw (.tooManyDeclarations report.declarations.length)
  let (_, _, names) ← report.declarations.foldlM (fun (prior, tail, seen) entry => do
    let role ← roleOf entry.role
    let reported := entry.name.toList
    let invalid := Error.invalidNameAt entry.site
    if entry.site < prior || !asciiIdentifier reported then throw invalid
    let (_, nameStart) ← CheckedInput.require invalid (SourceByteCursor.advance false tail (entry.site - prior) [])
    let (observed, remaining) ← CheckedInput.require invalid (SourceByteCursor.advance true nameStart reported.length [])
    if observed != reported || remaining.head?.any (fun c => identifierContinuation c || c == '\\') then
      throw invalid
    return (entry.site + reported.length, remaining, ⟨entry.site, observed, role⟩ :: seen))
    (0, file.source.toList, [])
  return ⟨file.scope, file.language, names.reverse⟩

def assess (policy : Policy) (report : Report) (file : File) : Except Error (Assessment Inventory Nat Unit) := do
  let standard ← policy.approved file
  return ⟨← report.bind file, .sourceCode, [standard.rule]⟩

def mismatches (policy : Policy) (report : Report) (file : File) : Except Error (List Nat) := do
  let standard ← policy.approved file
  return standard.mismatches (← report.bind file)

end CWE.Conventions.Naming.Source
