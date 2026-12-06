import Vulnology.Theories.Material
import Vulnology.Theories.SourceDeclaration
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CallbackBody

structure Symbol where
  name : String
  site : Nat
  span : SourceByteSpan
  deriving Lean.FromJson

inductive Kind where | call | store
  deriving DecidableEq, Lean.FromJson

structure Operation where
  kind : Kind
  span : SourceByteSpan
  target : Symbol
  deriving Lean.FromJson

structure Report where
  format : String
  language : String
  source_sha256 : String
  target : String
  function : String
  callback : SourceDeclaration.Function
  operations : List Operation
  table : Symbol
  members : List String
  deriving Lean.FromJson

structure Selection where
  name : String
  declaration : Nat
  reportRevision : String
  deriving Lean.FromJson

structure Approval where
  sourceRevision : String
  table : String
  tableSite : Nat
  functions : List Selection
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | wrongTarget | differentSource | differentTable
  | unknownSelection | ambiguousSelection | differentReport | differentFunction
  | invalidBody | differentDeclaration (site : Nat) | invalidOperation (site : Nat)
  deriving DecidableEq

private def code (source : String) (start stop : Nat) (expected : String) : Bool :=
  ((SourceByteSpan.mk start stop).read source).any fun raw =>
    String.mk (raw.toList.filter (!·.isWhitespace)) == expected

private def Symbol.matches (s : Symbol) (source before after : String) : Bool :=
  code source s.span.start_byte s.site before && SourceByteSpan.identifier source s.site s.name &&
    code source (s.site + s.name.utf8ByteSize) s.span.end_byte after

private def checkBody (r : Report) (source : String) : Except Error Unit := do
  let f := r.callback
  let [p] := f.parameters | throw .invalidBody
  if r.operations.length > 64 || p.type != "int" || !code source f.declaration.start_byte f.site "void" ||
      !SourceByteSpan.identifier source f.site f.name || !SourceByteSpan.identifier source p.site p.name ||
      !code source (f.site + f.name.utf8ByteSize) p.site "(int" then throw .invalidBody
  let mut cursor := p.site + p.name.utf8ByteSize
  let mut preceding := "){"
  for op in r.operations do
    let t := op.target
    let site := op.span.start_byte
    let (before, afterDecl, afterUse) := match op.kind with
      | .call => ("externvoid", "()", "()")
      | .store => ("externint", "", "=" ++ p.name)
    if t.span.end_byte > f.declaration.start_byte || !t.matches source before afterDecl then
      throw (.differentDeclaration t.site)
    if !code source cursor site preceding || !SourceByteSpan.identifier source site t.name ||
        !code source (site + t.name.utf8ByteSize) op.span.end_byte afterUse then throw (.invalidOperation site)
    cursor := op.span.end_byte
    preceding := ";"
  if !code source cursor f.declaration.end_byte (preceding ++ "}") then throw .invalidBody

structure Observation where
  member : Bool
  operations : List Operation

/-- The compiler resolves declarations in the closed translation unit. The
approved table and selected definition bind the product-specific deployment. -/
def inspect (r : Report) (source sr rr name : String) (p : Approval) : Except Error Observation := do
  if r.format != "witness-callback-body-source/1" || r.language != "cpp" then throw .wrongFormat
  if r.target != "x86_64-unknown-linux-gnu" then throw .wrongTarget
  if !SourceDigest.isSha256 sr || p.sourceRevision != sr || r.source_sha256 != sr then throw .differentSource
  let f ← CheckedInput.lookupUnique .unknownSelection .ambiguousSelection name (p.functions.map fun x => (x.name,x))
  if !SourceDigest.isSha256 rr || f.reportRevision != rr then throw .differentReport
  if r.function != name || r.callback.name != name || r.callback.site != f.declaration then throw .differentFunction
  let t := r.table
  if t.name != p.table || t.site != p.tableSite || t.span.start_byte < r.callback.declaration.end_byte ||
      r.members.isEmpty || r.members.length > 64 ||
      !r.members.all (fun member => SourceByteSpan.identifier member 0 member) ||
      !t.matches source "void(*const" ("[])(int)={" ++ ",".intercalate r.members ++ "}") then throw .differentTable
  checkBody r source
  return ⟨r.members.contains name, r.operations⟩

end CallbackBody
