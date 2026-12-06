import Vulnology.Theories.Material
import Vulnology.CWE.ReflectiveSelection
import Vulnology.CWE.JavaCallSites
import Vulnology.Theories.SourceInspectionRule

namespace CWE.ReflectiveSelection.Source

open JavaObjectMethod

structure Key where
  input : String
  fixed : Bool
  construct : Bool
  display : Bool
  deriving DecidableEq, BEq, Lean.FromJson

structure Run extends Key where
  selected : Option String
  created : Option String
  output : Option String
  deriving Lean.FromJson

structure Classes where
  «ColorRegistry.class» : String
  «ColorRegistryRun.class» : String
  «ColorRegistry$Tone.class» : String
  «ColorRegistry$Sky.class» : String
  «ColorRegistry$Leaf.class» : String
  deriving DecidableEq, Lean.FromJson

private def Classes.revisions (c : Classes) :=
  [c.«ColorRegistry.class»,c.«ColorRegistryRun.class»,c.«ColorRegistry$Tone.class»,c.«ColorRegistry$Sky.class»,c.«ColorRegistry$Leaf.class»]

structure Report extends Calls.Report where
  runnerRevision : String
  classes : Classes
  trials : List Run
  deriving Lean.FromJson

structure Review extends Approval where
  runnerRevision : String
  classes : Classes
  environment : Option String
  external : Option Bool
  permitted : Option (List String)
  selected : Option Key
  peerInput : Option String
  deriving Lean.FromJson

inductive Error where
  | compiler (reason : JavaObjectMethod.Error) | differentMethod | differentCalls | differentRuntime
  | unknownEnvironment | differentEnvironment | differentTrials | differentSelection | differentInstance | differentOutput
  | missingRun | missingPeer | unknownRun | duplicateRun | sameInput | unknownOrigin | missingPolicy | differentPolicy
  deriving DecidableEq

private def signature (owner name : String) (types : List String) : Calls.ExactSignature :=
  ⟨⟨owner,name,types.length⟩,types⟩

private def expectedCalls :=
  let marker := signature "java.util.function.Consumer" "accept" ["java.lang.Object"]
  [signature "java.util.Map" "get" ["java.lang.Object"],
   signature "java.lang.Class" "getDeclaredConstructor" ["java.lang.Class[]"],marker,
   signature "java.lang.reflect.Constructor" "newInstance" ["java.lang.Object[]"],marker,marker,
   signature "sample.ColorRegistry.Tone" "display" []]

private def sky := "sample.ColorRegistry$Sky"
private def leaf := "sample.ColorRegistry$Leaf"

private def keys : List Key :=
  let bits := [false,true]
  ["sky","leaf","blank"].flatMap fun input => bits.flatMap fun fixed =>
    bits.flatMap fun construct => bits.map fun display => ⟨input,fixed,construct,display⟩

private def validateRun (t : Run) : Except Error Unit := do
  let (chosen,value) ← match if t.fixed then "sky" else t.input with
    | "sky" => pure (some sky,some "blue")
    | "leaf" => pure (some leaf,some "green")
    | "blank" => pure (none,none)
    | _ => throw .unknownRun
  if t.selected != chosen then throw .differentSelection
  if t.created != (if t.construct then chosen else none) then throw .differentInstance
  if t.output != (if t.construct && t.display then value else none) then throw .differentOutput

private def validate (r : Report) (source sr rr : String) (a : Review) : Except Error Unit := do
  let calls ← (r.toReport.checked "witness-java-reflective-selection/1" source sr rr (some a.toApproval)).mapError .compiler
  if r.method.toSignature != ⟨"sample.ColorRegistry","select",7⟩ then throw .differentMethod
  let targets ← (calls.mapM Calls.Call.exactTarget).mapError .compiler
  if targets != expectedCalls then throw .differentCalls
  if !SourceDigest.isSha256 r.runnerRevision || a.runnerRevision != r.runnerRevision ||
      a.classes != r.classes || !r.classes.revisions.all SourceDigest.isSha256 then throw .differentRuntime
  if (← CheckedInput.require .unknownEnvironment a.environment) != "local-color-registry" then throw .differentEnvironment
  if r.trials.map Run.toKey != keys then throw .differentTrials
  r.trials.forM validateRun

private def lookup (r : Report) (key : Key) : Except Error Run :=
  CheckedInput.lookupUnique .unknownRun .duplicateRun key (r.trials.map fun t => (t.toKey,t))

private def selected (r : Report) (source sr rr : String) (a : Review) : Except Error Run := do
  validate r source sr rr a
  lookup r (← CheckedInput.require .missingRun a.selected)

/-- Both outcomes are known because this run is in the complete trial inventory.
An unregistered choice has a witnessed refusal. -/
private def outcome (t : Run) : Outcome String :=
  match t.selected with | none => .refused | some target => .selected target

private def observedChoice (r : Report) (source sr rr : String) (a : Review) : Except Error Pair := do
  let t ← selected r source sr rr a
  let peer ← CheckedInput.require .missingPeer a.peerInput
  if peer == t.input then throw .sameInput
  let before ← lookup r {t.toKey with input := peer}
  return ⟨← CheckedInput.require .unknownOrigin a.external,t.selected.isSome,some (outcome before),some (outcome t),none⟩

def controlRule : SourceInspection.Rule Report Review Error Pair where
  inspect := observedChoice
  meaning := Pair.controlled
  decideMeaning _ := inferInstance

def improperRule : SourceInspection.Rule Report Review Error Pair where
  inspect r source sr rr a := do
    let choice ← observedChoice r source sr rr a
    let permitted ← CheckedInput.require .missingPolicy a.permitted
    if !permitted.Nodup || permitted.length != 2 || !permitted.contains sky || !permitted.contains leaf then throw .differentPolicy
    return {choice with permitted := some permitted}
  meaning := Pair.weakness
  decideMeaning _ := inferInstance

def constructedRule : SourceInspection.Rule Report Review Error Run where
  inspect := selected
  meaning t := t.created.isSome = true
  decideMeaning _ := inferInstance

def displayedRule : SourceInspection.Rule Report Review Error Run where
  inspect := selected
  meaning t := t.output.isSome = true
  decideMeaning _ := inferInstance

end CWE.ReflectiveSelection.Source
