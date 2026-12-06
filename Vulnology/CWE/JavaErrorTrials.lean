import Vulnology.Theories.Material
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.TomcatCoreRelease

namespace CWE.RuntimeErrorPublication.Java

structure Trial where
  mode : String
  handled : Bool
  escaped : Option String
  body : String
  deriving BEq

/-- Missing the exception field is an incomplete receipt. JSON null means the invocation returned. -/
instance : Lean.FromJson Trial where
  fromJson? j := do
    return ⟨← j.getObjValAs? String "mode", ← j.getObjValAs? Bool "handled",
      ← Lean.fromJson? (← j.getObjVal? "escaped"), ← j.getObjValAs? String "body"⟩

structure Report where
  format : String
  source_sha256 : String
  compiler : JavaObjectMethod.Compiler
  container : String
  coreRevision : String
  marker : String
  trials : List Trial
  deriving Lean.FromJson

structure Selection where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  selectedMode : String
  handled : Bool
  marker : String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentToolchain | differentInventory
  | differentMarker | missingClassification | unknownMode | missingAudience | differentAudience
  | unknownAvailability | missingControl | inconsistentControl
  deriving DecidableEq

inductive Mode where | servletDetail | servletMinimal | servletPage | jvmDefault | jvmHandler
  deriving DecidableEq

private def Mode.name : Mode → String
  | .servletDetail => "servlet-detail" | .servletMinimal => "servlet-minimal" | .servletPage => "servlet-page"
  | .jvmDefault => "jvm-default" | .jvmHandler => "jvm-handler"

def Mode.isServlet : Mode → Bool
  | .servletDetail | .servletMinimal | .servletPage => true
  | .jvmDefault | .jvmHandler => false

private def modes : List Mode := [.servletDetail,.servletMinimal,.servletPage,.jvmDefault,.jvmHandler]
private def exceptionClass := "sample.CardNotice$CardFailure"
private def heading := "<h1>HTTP Status 500 – Internal Server Error</h1>"

private def body (marker : String) : Mode → String
  | .servletDetail =>
    heading ++ "<hr class=\"line\" /><p><b>Type</b> Exception Report</p><p><b>Message</b> " ++ marker ++
      "</p><p><b>Description</b> The server encountered an unexpected condition that prevented it from fulfilling the request.</p>" ++
      "<p><b>Exception</b></p><pre>" ++ exceptionClass ++ ": " ++ marker ++
      "\n</pre><p><b>Note</b> The full stack trace of the root cause is available in the server logs.</p><hr class=\"line\" />"
  | .servletMinimal => heading
  | .servletPage | .jvmHandler => "Unhandled sample error: " ++ marker ++ "\n"
  | .jvmDefault => "Exception in thread \"sample-worker\" " ++ exceptionClass ++ ": " ++ marker ++ "\n"

private def expected (marker : String) (handled : Bool) (mode : Mode) : Trial :=
  ⟨mode.name,handled,if handled then none else some exceptionClass,if handled then "" else body marker mode⟩

private def reviewedSource (source revision marker : String) : Bool :=
  let bind := fun (label sr : String) =>
    marker == label && revision == sr &&
      ("        CardFailure() { super(\"" ++ label ++ "\", null, false, false); }\n").toList.isPrefixOf (source.toList.drop 350)
  bind "SAMPLE_CARD_DETAIL" "7374cdc521878ed362cea543f77b4a1e65b7608f3cf3b6c4dc1cd94f5e99d526" ||
    bind "SAMPLE_CARD_REFERENCE" "81b2515cd28fbda61097b0f9eadd3309af91c423be629437946b4374cf755cd2"

def Report.check (r : Report) (source sr rr : String) (a : Selection) : Except Error Unit := do
  if r.format != "witness-java-error-publication/1" then throw .wrongFormat
  if r.source_sha256 != sr || a.scope != ⟨"java",sr,"sample.CardNotice"⟩ ||
      source.utf8ByteSize > 32768 || !reviewedSource source sr r.marker then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !r.compiler.matches a.compiler 2 || !TomcatCore.matchesRelease r.container r.coreRevision then throw .differentToolchain
  if r.trials != [false,true].flatMap (fun h => modes.map (expected r.marker h)) then throw .differentInventory
  if a.marker != r.marker then throw .differentMarker

def Report.select (r : Report) (a : Selection) : Except Error (Mode × Trial) := do
  let mode ← CheckedInput.require .unknownMode (modes.find? (fun m => m.name == a.selectedMode))
  let trial ← CheckedInput.require .differentInventory (r.trials.find? (fun t => t.mode == mode.name && t.handled == a.handled))
  return (mode, trial)

end CWE.RuntimeErrorPublication.Java
