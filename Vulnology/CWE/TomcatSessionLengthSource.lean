import Vulnology.Theories.Material
import Vulnology.CWE.SessionIdentifierLength
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceXmlTags
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.TomcatCoreRelease

namespace CWE.SessionLength.Tomcat

open JavaObjectMethod

structure Report where
  format : String
  source_sha256 : String
  compiler : Compiler
  container : String
  coreRevision : String
  manager : String
  generator : String
  declaredBytes : Option Nat
  declaredRoute : Option String
  observedBytes : Nat
  observedRoute : String

/-- Explicit JSON null records a successfully inspected absent attribute.
A missing declaration field would leave the origin of the reading unknown. -/
instance : Lean.FromJson Report where
  fromJson? j := do
    let read := fun (k : String) => j.getObjVal? k
    return ⟨← Lean.fromJson? (← read "format"), ← Lean.fromJson? (← read "source_sha256"),
      ← Lean.fromJson? (← read "compiler"), ← Lean.fromJson? (← read "container"),
      ← Lean.fromJson? (← read "coreRevision"), ← Lean.fromJson? (← read "manager"),
      ← Lean.fromJson? (← read "generator"), ← Lean.fromJson? (← read "declaredBytes"),
      ← Lean.fromJson? (← read "declaredRoute"), ← Lean.fromJson? (← read "observedBytes"),
      ← Lean.fromJson? (← read "observedRoute")⟩

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : Compiler
  coreRevision : String
  selectedApplicationContext : Option Bool
  unit : Option String
  minimum : Option Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentContainer | differentCompiler
  | missingContextReview | unselectedContext | invalidDeclaration | differentXML | differentReading | missingUnit | unknownUnit | missingMinimum
  deriving DecidableEq

private def tags (r : Report) : List SourceXML.Tag :=
  let bytes := r.declaredBytes.toList.map fun n => ("sessionIdLength",toString n)
  let route := r.declaredRoute.toList.map fun s => ("jvmRoute",s)
  [⟨"Context",[],none⟩,⟨"Manager",[],none⟩,⟨"SessionIdGenerator",bytes ++ route,none⟩,
   ⟨"/SessionIdGenerator",[],none⟩,⟨"/Manager",[],none⟩,⟨"/Context",[],none⟩]

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-tomcat-session-length/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr ||
      a.scope.language != "xml" || a.scope.callable != "Context/Manager/SessionIdGenerator" then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !r.compiler.matches a.compiler 1 then throw .differentCompiler
  if !TomcatCore.matchesRelease r.container r.coreRevision || r.manager != "org.apache.catalina.session.StandardManager" ||
      r.generator != "org.apache.catalina.util.StandardSessionIdGenerator" ||
      a.coreRevision != r.coreRevision then throw .differentContainer
  if !(r.declaredBytes.all fun n => n ≤ 2147483647) ||
      !(r.declaredRoute.all fun s => !s.isEmpty && s.length ≤ 32 && s.toList.all Char.isAlphanum) then throw .invalidDeclaration
  if source.utf8ByteSize > 32768 || !SourceXML.matchesTags source none (tags r) then throw .differentXML
  -- These are the verified initial settings of this particular container release.
  -- Both getters must agree even when the corresponding attribute was omitted.
  if r.observedBytes != r.declaredBytes.getD 16 || r.observedRoute != r.declaredRoute.getD "" then throw .differentReading
  let selected ← CheckedInput.require .missingContextReview a.selectedApplicationContext
  if !selected then throw .unselectedContext
  let name ← CheckedInput.require .missingUnit a.unit
  let unit ← match name with
    | "octets" => pure LengthUnit.bytes
    | "hex digits" => pure LengthUnit.hexDigits
    | _ => throw .unknownUnit
  return ⟨r.observedBytes,unit,← CheckedInput.require .missingMinimum a.minimum⟩

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.finding
  decideMeaning _ := inferInstance

end CWE.SessionLength.Tomcat
