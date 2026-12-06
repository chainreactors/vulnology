import Vulnology.Theories.Material
import Vulnology.CWE.DirectiveGrammar
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.DirectiveGrammar.Java

structure Sites where
  expression : Nat
  replace : Nat
  caption : Nat
  formatToCharacterIterator : Nat
  deriving Lean.FromJson

structure Trial where
  label : String
  expression : String
  image : String
  decoded : String
  nodes : List String
  pattern : String
  rendered : String
  roles : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler : JavaObjectMethod.Compiler
  runtimeImage : String
  elRevision : String
  release : String
  sites : Sites
  trials : List Trial
  deriving Lean.FromJson

structure Reader where
  callable : String
  label : String
  parser : String
  phase : Option String
  deriving Lean.FromJson

structure Origin where
  callable : String
  label : String
  external : Option Bool
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  runtimeImage : String
  elRevision : String
  label : String
  reader : Option Reader
  origin : Option Origin
  deriving Lean.FromJson

inductive Error where
  | source | report | toolchain | engine | sites | inventory | expressionSpelling | expressionTree | literalValue
  | templatePattern | templateOutput | argumentFields | differentScope | unknownLabel | missingReader | wrongReader
  | missingOrigin | differentOrigin | unknownOrigin
  deriving DecidableEq

private def labels := ["Cedar","Editor's card","Blue\\Violet","Brace {Blue}","Total $4",""]
private def literalNodes := ["AstCompositeExpression","AstDynamicExpression","AstString"]
private def captionPattern := "Edition {0}"
private def heading := "Edition "

private def quote (s : String) : String :=
  "'" ++ String.mk (s.toList.flatMap fun c => if c == '\\' || c == '\'' then ['\\',c] else [c]) ++ "'"

private def Trial.check (t : Trial) : Except Error Unit := do
  if t.expression != "$" ++ "{" ++ quote t.label ++ "}" then throw .expressionSpelling
  if t.nodes != literalNodes then throw .expressionTree
  if t.image != "'" ++ t.label ++ "'" || t.decoded != t.label then throw .literalValue
  if t.pattern != captionPattern then throw .templatePattern
  if t.rendered != heading ++ t.label then throw .templateOutput
  if t.roles != String.mk (List.replicate heading.length 'L' ++ List.replicate t.label.length 'A') then throw .argumentFields

private def callable : Role → String | .expression => "expression" | .template => "caption"
private def parser : Role → String | .expression => "Apache Unified EL" | .template => "java.text.MessageFormat"
private def phase : Role → String | .expression => "parse literal" | .template => "render one field"

def inspect (role : Role) (r : Report) (source sr rr : String) (a : Review) : Except Error Assessment := do
  if r.format != "witness-edition-wording/1" || sr != "23af9b8e3a8c454763e367ac80a4d9082a9f0456a01cf09313d8e35340d91874" ||
      a.scope.revision != sr || r.source_sha256 != sr then throw .source
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
  if !r.compiler.matches a.compiler 1 || !SourceDigest.isSha256 r.runtimeImage || r.runtimeImage != a.runtimeImage then throw .toolchain
  if r.release != "9.0.100" || r.elRevision != "b31b26522286f081f654022a6e373c2fa1f648ee348998b9f2774b2be173237c" ||
      a.elRevision != r.elRevision then throw .engine
  if ![(r.sites.expression,"expression"),(r.sites.replace,"replace"),(r.sites.caption,"caption"),
      (r.sites.formatToCharacterIterator,"formatToCharacterIterator")].all
      (fun (position,name) => SourceByteSpan.identifier source position name) then throw .sites
  if r.trials.map Trial.label != labels then throw .inventory
  r.trials.forM Trial.check
  if a.scope.language != "java" || a.scope.callable != callable role then throw .differentScope
  let t ← CheckedInput.require .unknownLabel (r.trials.find? (fun v => v.label == a.label))
  let reader ← CheckedInput.require .missingReader a.reader
  if (reader.callable,reader.label) != (a.scope.callable,a.label) || reader.parser != parser role ||
      reader.phase != some (phase role) then throw .wrongReader
  let origin ← CheckedInput.require .missingOrigin a.origin
  if (origin.callable,origin.label) != (a.scope.callable,a.label) then throw .differentOrigin
  let external ← CheckedInput.require .unknownOrigin origin.external
  let special := t.label.toList.any (fun c => ['\\','\'','{','}','$'].contains c)
  match role with
  | .expression => return ⟨external,true,special,true,false,⟨literalNodes,[t.label]⟩,⟨t.nodes,[t.decoded]⟩⟩
  | .template =>
    let argument := String.mk ((t.rendered.toList.zip t.roles.toList).filterMap (fun (c,tag) => if tag == 'A' then some c else none))
    return ⟨external,true,special,false,true,⟨[captionPattern],[t.label]⟩,⟨[t.pattern],[argument]⟩⟩

def rule (role : Role) : SourceInspection.Rule Report Review Error Assessment where
  inspect := inspect role
  meaning a := Failure a.grammar role ()
  decideMeaning _ := inferInstance

def expression := rule .expression
def template := rule .template

end CWE.DirectiveGrammar.Java
