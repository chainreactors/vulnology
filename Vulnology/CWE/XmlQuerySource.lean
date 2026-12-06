import Vulnology.Theories.Material
import Vulnology.CWE.XmlQuery
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.CheckedInput

namespace CWE.XMLQuery.Gallery

structure Trial where
  language : Language
  tone : String
  titles : List String
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  catalogRevision : String
  javaRevision : String
  jdkModules : String
  basexRevision : String
  driverRevision : String
  sites : List Nat
  jdk : String
  store : String
  xpathReader : String
  xqueryReader : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : String
  sourceRevision : String
  reportRevision : String
  catalogRevision : String
  basexRevision : String
  driverRevision : String
  language : Language
  tone : String
  upstream : Option Bool
  intended : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongCatalog | wrongEvaluator | wrongDriver | wrongScope | wrongSite
  | wrongDatabase | wrongTrials | unknownTrial | unknownOrigin | unknownIntent
  deriving DecidableEq

def catalog : List (String × String) := [("blue","Harbor"),("green","Meadow"),("blue","Sky")]

def selected (tone : String) : List String := (catalog.filter (·.1 == tone)).map (·.2)

def tones : List String := ["blue","green","amber"]

def languages : List Language := [.xpath,.xquery]

def expected : List (String × Language) := tones.flatMap fun tone => languages.map ((tone,·))

def calls : List String :=
  ["newDefaultInstance().newXPath()","setXPathVariableResolver(name -> new QName(\"tone\").equals(name) ? tone : null)",
   "compile(\"/catalog/title[@tone=$tone]/text()\")","evaluate(catalog.toJava(), XPathConstants.NODESET)",
   "QueryProcessor(expression, database)","context(catalog)","variable(\"tone\", tone)","value()"]

def xqueryAssignment : String :=
  "String expression = \"declare variable $tone external; /catalog/title[@tone=$tone]/string()\";\n" ++
  "        try (var read = new "

private def reads (source : String) (site : Nat) (text : String) : Bool :=
  SourceByteSpan.read ⟨site,site + text.utf8ByteSize⟩ source == some text

def boundExpressions (source : String) (sites : List Nat) : Bool :=
  sites.length == calls.length && (sites.zip calls).all (fun (site,text) => reads source site text) &&
    (sites.zip sites.tail).all (fun (a,b) => a < b) &&
    match sites[4]? with
    | some processor => reads source (processor - xqueryAssignment.utf8ByteSize) xqueryAssignment
    | none => false

structure Evidence where
  language : Language
  external : Bool
  intended : List String
  actual : List String

def Evidence.observation (e : Evidence) : Observation :=
  ⟨e.language,e.external,false,true,false,e.intended,e.actual⟩

theorem Evidence.bound (e : Evidence) : ¬ Violation e.language e.observation.model () := fun h =>
  Bool.false_ne_true ((e.observation.checked e.language).1 h).2.2.2.2.1

def inspect (r : Report) (source sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-gallery-xml-query/1" || source.isEmpty || !SourceDigest.isSha256 sr ||
      sr != a.sourceRevision || sr != r.sourceRevision then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.catalogRevision || r.catalogRevision != a.catalogRevision then throw .wrongCatalog
  if !SourceDigest.isSha256 r.basexRevision || r.basexRevision != a.basexRevision ||
      ![r.javaRevision,r.jdkModules].all SourceDigest.isSha256 || r.jdk.isEmpty ||
      r.xpathReader != "com.sun.org.apache.xpath.internal.jaxp.XPathFactoryImpl" ||
      r.xqueryReader != "org.basex.query.QueryProcessor" then throw .wrongEvaluator
  if !SourceDigest.isSha256 r.driverRevision || r.driverRevision != a.driverRevision then throw .wrongDriver
  if a.scope != "bound-xml-database-read" then throw .wrongScope
  if !boundExpressions source r.sites then throw .wrongSite
  if r.store != "gallery" then throw .wrongDatabase
  if r.trials.map (fun t => (t.tone,t.language)) != expected ||
      !r.trials.all (fun t => t.titles == selected t.tone) then throw .wrongTrials
  let t ← match r.trials.find? (fun t => t.tone == a.tone && t.language == a.language) with
    | some t => pure t
    | none => throw .unknownTrial
  return ⟨t.language,← CheckedInput.require .unknownOrigin a.upstream,
    ← CheckedInput.require .unknownIntent a.intended,t.titles⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning e := Violation e.language e.observation.model ()
  decideMeaning e := isFalse e.bound

end CWE.XMLQuery.Gallery
