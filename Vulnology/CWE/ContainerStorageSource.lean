import Vulnology.Theories.Material
import Vulnology.CWE.ContainerStorage
import Vulnology.Theories.TomcatCoreRelease
import Vulnology.Theories.JavacIdentity
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ContainerStorage.Tomcat

inductive Sample where | label | plain | card | opaqueCard deriving DecidableEq, Lean.FromJson
inductive Member where | absent | label | opaque deriving DecidableEq, Lean.FromJson

structure Trial where
  sample : Sample
  store : Bool
  sink : Destination
  nominal : Bool
  member : Member
  retained : Bool
  submitted : Bool
  bytes : Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  slot : String
  compiler : JavaObjectMethod.Compiler
  container : String
  coreRevision : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : JavaObjectMethod.Compiler
  container : String
  coreRevision : String
  slot : String
  sample : Option Sample
  store : Option Bool
  sink : Option Destination
  owner : Option String
  protocol : Option String
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentCompiler | differentContainer | differentAttribute
  | missingProtocol | unsupportedProtocol | missingOwner | differentOwner | differentTrials
  | differentLayout | differentRetention | differentSubmission | invalidByteCount | missingSelection
  deriving DecidableEq

private def program (slot : String) : String :=
  "package sample;\n\nimport java.io.Serializable;\nimport javax.servlet.http.HttpSession;\n\npublic final class SessionPalette {\n    public static final String SLOT = \"" ++ slot ++ "\";\n\n    public static final class Card implements Serializable {\n        private static final long serialVersionUID = 1L;\n        public final Object member;\n        Card(Object member) { this.member = member; }\n    }\n\n    public static Object value(String name) {\n        return switch (name) {\n            case \"label\" -> \"blue\";\n            case \"plain\" -> new Object();\n            case \"card\" -> new Card(\"blue\");\n            case \"opaqueCard\" -> new Card(new Object());\n            default -> throw new IllegalArgumentException(\"unknown sample\");\n        };\n    }\n\n    public static void bind(HttpSession session, Object value, boolean store) {\n        if (store) session.setAttribute(SLOT, value);\n    }\n}\n"

private def Sample.layout : Sample → Bool × Member
  | .label => (true,.absent)
  | .plain => (false,.absent)
  | .card => (true,.label)
  | .opaqueCard => (true,.opaque)

private def inventory : List (Sample × Bool × Destination) :=
  [Sample.label,.plain,.card,.opaqueCard].flatMap fun sample =>
    [false,true].flatMap fun store => [Destination.idle,.memory,.disk].map fun sink => (sample,store,sink)

private def Trial.key (r : Trial) := (r.sample,r.store,r.sink)

private def Trial.check (r : Trial) : Except Error Unit := do
  if (r.nominal,r.member) != r.sample.layout then throw .differentLayout
  if r.retained != r.store then throw .differentRetention
  -- The pinned StandardSession admits normal objects in this local session
  -- and submits only retained marker-eligible values to the chosen stream.
  if r.submitted != (r.retained && r.nominal && r.sink != .idle) then throw .differentSubmission
  if r.bytes > 16384 || (r.bytes == 0) != (r.sink == .idle) then throw .invalidByteCount

private def Trial.observation (r : Trial) : Observation :=
  let fields := match r.member with
    | .absent => []
    | m => [⟨0,true,true,false,true,decide (m = .label)⟩]
  ⟨r.nominal,fields,r.retained,r.sink,r.submitted⟩

private def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-tomcat-session-storage/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope.revision != sr ||
      a.scope.language != "java" || a.scope.callable != "sample.SessionPalette.bind" then throw .differentSource
  if r.slot != a.slot || !["swatch","caption"].contains r.slot then throw .differentAttribute
  if src != program r.slot then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !r.compiler.matches a.compiler 1 then throw .differentCompiler
  if !TomcatCore.matchesRelease r.container r.coreRevision || r.container != a.container ||
      r.coreRevision != a.coreRevision then throw .differentContainer
  if (← CheckedInput.require .missingOwner a.owner) != "org.apache.catalina.session.StandardSession" then throw .differentOwner
  if (← CheckedInput.require .missingProtocol a.protocol) != "java-default-serialization" then throw .unsupportedProtocol
  if r.trials.map Trial.key != inventory then throw .differentTrials
  r.trials.forM Trial.check
  let key := (← CheckedInput.require .missingSelection a.sample,← CheckedInput.require .missingSelection a.store,
              ← CheckedInput.require .missingSelection a.sink)
  let trial ← CheckedInput.require .missingSelection (r.trials.find? fun row => row.key == key)
  return trial.observation

def sessionRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.session
  decideMeaning _ := inferInstance

def diskRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.disk
  decideMeaning _ := inferInstance

def markerRule : SourceInspection.Rule Report Review Error Observation where
  inspect := inspect
  meaning := Observation.withoutMarker
  decideMeaning _ := inferInstance

end CWE.ContainerStorage.Tomcat
