import Vulnology.Theories.Material
import Vulnology.CWE.ServerErrorDisplay
import Vulnology.CWE.JavaErrorTrials
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.DataTransform

namespace CWE.ServerErrorDisplay.Source

open RuntimeErrorPublication.Java

structure Screen where
  mode : String
  handled : Bool
  body : String
  visible : String
  hidden : String
  deriving Lean.FromJson

structure BrowserReport where
  format : String
  source_sha256 : String
  browser : String
  control : String
  trials : List Screen
  deriving Lean.FromJson

inductive Issuer where | container | application
  deriving Lean.FromJson, DecidableEq

inductive Surface where | visible | hidden
  deriving Lean.FromJson

structure Review extends Selection where
  screenRevision : String
  browser : String
  issuer : Option Issuer
  surface : Option Surface
  sensitive : Option Bool
  deriving Lean.FromJson

structure Receipts where
  publication : Report
  screen : BrowserReport
  screenRevision : String

inductive Error where
  | publication (reason : RuntimeErrorPublication.Java.Error)
  | wrongDisplay | differentPublication | differentScreen | differentBrowser
  | wrongInventory | notServlet | missingIssuer | missingSurface | missingClassification
  deriving DecidableEq

/-- Only applied to bodies already validated by the closed Tomcat publication
contract. Its inert tags have no attributes containing '<' or '>'. -/
private def outsideTags (inside : Bool) : List Char → List Char
  | [] => []
  | '<' :: tail => outsideTags true tail
  | '>' :: tail => outsideTags false tail
  | c :: tail => if inside then outsideTags true tail else c :: outsideTags false tail

private def samePresentation (s : Screen) (t : Trial) : Bool :=
  s.mode == t.mode && s.handled == t.handled && s.body == t.body && s.hidden == "" &&
    s.visible.toList == outsideTags false t.body.toList

def inspect (r : Receipts) (source sr rr : String) (p : Review) : Except Error Observation := do
  (r.publication.check source sr rr p.toSelection).mapError Error.publication
  let (mode,t) ← (r.publication.select p.toSelection).mapError Error.publication
  if !mode.isServlet then throw .notServlet
  if r.screen.format != "witness-server-error-display/1" || r.screen.control != "body" then throw .wrongDisplay
  if r.screen.source_sha256 != rr then throw .differentPublication
  if !SourceDigest.isSha256 r.screenRevision || p.screenRevision != r.screenRevision then throw .differentScreen
  if p.browser.isEmpty || r.screen.browser != p.browser then throw .differentBrowser
  let responses := r.publication.trials.filter fun trial => "servlet-".toList.isPrefixOf trial.mode.toList
  if r.screen.trials.length != responses.length ||
      !(r.screen.trials.zip responses).all (fun (s,t) => samePresentation s t) then throw .wrongInventory
  let screen ← CheckedInput.require .wrongInventory (r.screen.trials.find? fun s => s.mode == t.mode && s.handled == t.handled)
  let issuer ← CheckedInput.require .missingIssuer p.issuer
  let surface ← CheckedInput.require .missingSurface p.surface
  let sensitive ← CheckedInput.require .missingClassification p.sensitive
  let observedIssuer := if mode = .servletPage then Issuer.application else Issuer.container
  let text := match surface with | .visible => screen.visible | .hidden => screen.hidden
  return ⟨!t.body.isEmpty, issuer == observedIssuer && t.escaped.isSome, !text.isEmpty,
    DataTransform.containsFragment r.publication.marker.toList t.body.toList, sensitive⟩

def rule : SourceInspection.Rule Receipts Review Error Observation where
  inspect := inspect
  meaning e := ServerGeneratedSensitiveErrorMessage e.model () () ()
  decideMeaning _ := inferInstance

end CWE.ServerErrorDisplay.Source
