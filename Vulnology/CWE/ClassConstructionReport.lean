import Vulnology.Theories.Material
import Vulnology.CWE.ClassConstructionRegion
import Vulnology.CWE.ClassDeclarationsSource
import Vulnology.Theories.CheckedInput

namespace CWE.ClassConstruction.Source

open ClassRelations.Source (File ClassDeclaration)

structure Binding where
  site : Nat
  name : String
  deriving BEq, Lean.FromJson

structure Scope where
  site : Nat
  end_byte : Nat
  owner : Nat
  kind : String
  body_byte : Option Nat
  name : Option Binding
  deriving Lean.FromJson

structure Occurrence where
  site : Nat
  end_byte : Nat
  region : Nat
  target : Nat
  reference : Nat
  destination : String
  storage : Option Binding
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  classes : List ClassDeclaration
  regions : List Scope
  creations : List Occurrence
  deriving Lean.FromJson

inductive Failure where
  | wrongFormat | wrongLanguage | differentRevision | missingApproval | differentReport | excessiveInventory
  | invalidClass (site : Nat) | invalidScope (site : Nat) | unknownScope (owner site : Nat)
  | invalidCreation (site : Nat) | invalidDestination (site : Nat)
  deriving DecidableEq

private def byteIs (text : String) (atByte : Nat) (c : String) :=
  (SourceByteSpan.mk atByte (atByte + 1)).read text == some c

private def Scope.read (s : Scope) (file : File) (classes : List ClassDeclaration) (previousEnd : Nat) :
    Except Failure RegionKind := do
  let err := Failure.invalidScope s.site
  let owner ← CheckedInput.require err (classes.find? (·.site == s.owner))
  if !(previousEnd ≤ s.site && owner.name_byte < s.site && s.site < s.end_byte && s.end_byte < owner.end_byte) ||
      (SourceByteCursor.advance false file.text.toList s.end_byte []).isNone then throw err
  let kind ← match s.kind, s.name with
    | "field", some b | "method", some b => do
      if !(s.site ≤ b.site && b.site + b.name.utf8ByteSize ≤ s.end_byte && SourceByteSpan.identifier file.text b.site b.name) then throw err
      pure (if s.kind == "field" then RegionKind.field else .method)
    | "staticBlock", none | "constructor", none => do
      let block := s.kind == "staticBlock"
      if !SourceByteSpan.identifier file.text s.site (if block then "static" else "constructor") then throw err
      pure (if block then RegionKind.staticBlock else .constructor)
    | _, _ => throw err
  match s.body_byte with
  | none => if kind != .field then throw err
  | some body =>
    if !(s.site ≤ body && body < s.end_byte) then throw err
    if kind != .field && !(byteIs file.text body "{" && byteIs file.text (s.end_byte - 1) "}") then throw err
  return kind

private def Occurrence.read (c : Occurrence) (file : File) (scopes : List Scope) (classes : List ClassDeclaration)
    (previousEnd : Nat) : Except Failure Creation := do
  let err := Failure.invalidCreation c.site
  let s ← CheckedInput.require err (scopes.find? (·.site == c.region))
  let body ← CheckedInput.require err s.body_byte
  let target ← CheckedInput.require err (classes.find? (·.site == c.target))
  if !(previousEnd ≤ c.site && body ≤ c.site && c.site + 3 ≤ c.reference &&
      c.reference + target.name.utf8ByteSize ≤ c.end_byte && c.end_byte ≤ s.end_byte) ||
      !SourceByteSpan.identifier file.text c.site "new" ||
      !SourceByteSpan.identifier file.text c.reference target.name then throw err
  let bad := Failure.invalidDestination c.site
  if s.kind == "field" && (c.destination != "fieldInitializer" || c.site != body) then throw bad
  let dest ← match c.destination, c.storage with
    | "returned", none => if s.kind == "method" then pure Destination.returned else throw bad
    | "discarded", none => pure .discarded
    | "localInitializer", some b => do
      if s.kind == "field" || !(body < b.site && b.site < c.site && SourceByteSpan.identifier file.text b.site b.name) then throw bad
      pure (.localInitializer b.site)
    | "fieldInitializer", some b => do
      if s.kind != "field" || s.name != some b then throw bad
      pure (.fieldInitializer b.site)
    | "fieldWrite", some b => do
      if !(scopes.any fun f => f.kind == "field" && f.owner == s.owner && f.name == some b) then throw bad
      pure (.fieldWrite b.site)
    | _, _ => throw bad
  return ⟨c.site, c.target, dest⟩

/-- The approved digest belongs to the complete compiler inventory for this
revision. An absent or empty selected region has a different outcome. -/
def inspect (r : Report) (file : File) (owner site : Nat) (digest : String) (approved : Option String) :
    Except Failure Region := do
  if r.format != "witness-class-construction-source/1" then throw .wrongFormat
  if r.language != "typescript" then throw .wrongLanguage
  if file.revision != r.source_sha256 then throw .differentRevision
  let approved ← CheckedInput.require .missingApproval approved
  if approved != digest then throw .differentReport
  if r.classes.length > 256 || r.regions.length > 1024 || r.creations.length > 1024 then throw .excessiveInventory
  (ClassRelations.Source.checkClasses r.classes file).mapError Failure.invalidClass
  let mut selected := none
  let mut previous := 0
  for scope in r.regions do
    let kind ← scope.read file r.classes previous
    if scope.site == site && scope.owner == owner then selected := some kind
    previous := scope.end_byte
  let kind ← CheckedInput.require (.unknownScope owner site) selected
  let mut creations := []
  previous := 0
  for occurrence in r.creations do
    let creation ← occurrence.read file r.regions r.classes previous
    if occurrence.region == site then creations := creation :: creations
    previous := occurrence.end_byte
  return ⟨kind, creations.reverse⟩

end CWE.ClassConstruction.Source
