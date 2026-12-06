import Vulnology.Theories.Material
import Vulnology.CWE.HibernateQuery
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.Hibernate.Read

open JavaObjectMethod

structure Method where
  api : String
  operation : String
  template : String
  createSite : Nat
  templateSite : Nat
  bindSite : Nat
  runSite : Nat
  deriving Lean.FromJson

structure Trial where
  api : String
  label : String
  prepared : String
  bound : String
  executions : Nat
  returned : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  compiler : Compiler
  classpath : String
  hibernate : String
  database : String
  methods : List Method
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  compiler : Compiler
  classpath : String
  api : String
  label : String
  upstream : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongCompiler | wrongLibraries | wrongScope | wrongSite
  | wrongTrials | unknownMethod | unknownTrial | unknownOrigin
  deriving DecidableEq

structure Statement where
  api : API
  name : String
  operation : String
  template : String
  prepared : String

def statements : List Statement :=
  [⟨.hql,"hql","createSelectionQuery","select cast(:label as String)","select cast(? as varchar)"⟩,
   ⟨.nativeSQL,"nativeSQL","createNativeQuery","select cast(:label as varchar(32))","select cast(? as varchar(32))"⟩]

def labels : List String := ["blue","green"]

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

def Method.literal (m : Method) (s : Statement) (source : String) : Bool :=
  let call := s.operation ++ "(\""
  m.api == s.name && m.operation == s.operation && m.template == s.template &&
    reads source m.createSite call && m.templateSite == m.createSite + call.utf8ByteSize &&
    reads source m.templateSite (s.template ++ "\", String.class)") &&
    m.templateSite < m.bindSite && reads source m.bindSite "setParameter(\"label\", label)" &&
    m.bindSite < m.runSite && reads source m.runSite "getSingleResult()"

def Trial.boundOnly (t : Trial) (s : Statement) : Bool :=
  t.api == s.name && t.prepared == s.prepared && t.bound == t.label && t.executions == 1 && t.returned == t.label

structure Evidence where
  api : API
  external : Bool

def Evidence.sample (e : Evidence) : Sample := ⟨e.api,e.api.language,e.external,true,false,false⟩

theorem Evidence.bound (e : Evidence) : ¬ e.sample.finding := fun h =>
  Bool.false_ne_true ((Sample.finding_iff _).1 h).2.2.2.1

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-hibernate-read/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.source_sha256 then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !r.compiler.matches a.compiler 1 then throw .wrongCompiler
  if !SourceDigest.isSha256 r.classpath || r.classpath != a.classpath ||
      r.hibernate != "6.6.41.Final" || r.database != "2.3.232 (2024-08-11)" then throw .wrongLibraries
  if a.scope != "hibernate-session-read" then throw .wrongScope
  if r.methods.length != statements.length ||
      !(r.methods.zip statements).all (fun (m,s) => m.literal s source) then throw .wrongSite
  if r.trials.map (fun t => (t.api,t.label)) != statements.flatMap (fun s => labels.map ((s.name,·))) ||
      !r.trials.all (fun t => statements.any t.boundOnly) then throw .wrongTrials
  let s ← match statements.find? (·.name == a.api) with
    | some s => pure s
    | none => throw .unknownMethod
  if !labels.contains a.label then throw .unknownTrial
  return ⟨s.api,← CheckedInput.require .unknownOrigin a.upstream⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := e.sample.finding
  decideMeaning e := isFalse e.bound

end CWE.Hibernate.Read
