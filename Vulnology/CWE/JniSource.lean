import Vulnology.Theories.Material
import Vulnology.Mod.JniBoundary
import Vulnology.CWE.JavaCallSites
import Vulnology.Theories.SourceInspectionRule

namespace CWE.JNI.Source

open JavaObjectMethod

structure Implementation where
  symbol : String
  returnSite : Nat
  value : Nat
  deriving Lean.FromJson

structure Trial where
  loaded : Bool
  requested : Bool
  linked : Bool
  result : Option Nat
  deriving Lean.FromJson, BEq

structure Binaries where
  clang : String
  header : String
  classRevision : String
  runnerRevision : String
  libraryRevision : String
  deriving Lean.FromJson, BEq

structure Report extends Calls.Report, Binaries where
  nativeRevision : String
  jniHeaders : List String
  prototypes : List String
  implementation : Implementation
  trials : List Trial
  deriving Lean.FromJson

structure Selection where
  loaded : Bool
  requested : Bool
  method : String
  deriving Lean.FromJson, BEq

/-- A governing output requirement is separate from both the JNI linkage and
the native source. It applies only to this implementation and returned field. -/
structure Requirement where
  libraryRevision : String
  nativeRevision : String
  symbol : String
  field : String
  required : Option Bool
  securityRelevant : Option Bool
  expected : Option Nat
  deriving Lean.FromJson

structure Review extends Approval where
  nativeRevision : String
  binaries : Binaries
  selected : Selection
  requirement : Option Requirement
  deriving Lean.FromJson

inductive Error where
  | header (reason : JavaObjectMethod.Error) | differentJavaSource | differentCSource | differentMethod | differentCall | differentToolchain
  | differentPrototypes | differentImplementation | differentTrials | unknownMethod | missingRequirement
  | differentRequirement | unknownRequirement | unknownSecurityRelevance | unknownExpectedValue
  deriving DecidableEq

private def owner := "sample.NativeSwatch"
private def symbol := "Java_sample_NativeSwatch_colour"
private def methods := ["colour","unused"]

structure Entry where
  trial : Trial
  implemented : Bool

def Entry.crossed (e : Entry) : Bool := e.implemented && e.trial.linked

def inspectEntry (native cr : String) (r : Report) (source sr rr : String) (a : Review) : Except Error Entry := do
  let calls ← (r.toReport.checked "witness-jni-swatch/1" source sr rr (some a.toApproval)).mapError .header
  if sr != "aac29576c6a4570ee54a3eb825091fbd018a5e4701ac7de397ad663cfd4afaf2" then throw .differentJavaSource
  if !SourceDigest.isSha256 cr || cr != r.nativeRevision || cr != a.nativeRevision then throw .differentCSource
  if r.method.toSignature != ⟨owner,"select",1⟩ then throw .differentMethod
  let [call] := calls | throw .differentCall
  let target ← call.exactTarget.mapError .header
  if target != ⟨⟨owner,"colour",0⟩,[]⟩ then throw .differentCall
  if a.binaries != r.toBinaries || ![r.clang,r.header,r.classRevision,r.runnerRevision,r.libraryRevision].all SourceDigest.isSha256 ||
      r.jniHeaders != ["1e03bd83d1662ac00647f7a06c11d32333767ee537803ec1d153e89888414520",
                      "8232a5a68d36060aaa426fbfdb4537983ecfdfc5fe07a43230005ddd1a4b986a"] then throw .differentToolchain
  if r.prototypes != methods.map ("Java_sample_NativeSwatch_" ++ ·) then throw .differentPrototypes
  let impl := r.implementation
  let body := "#include \"sample_NativeSwatch.h\"\n\nJNIEXPORT jint JNICALL Java_sample_NativeSwatch_colour(JNIEnv *environment, jclass owner) {\n    return "
  if impl.symbol != symbol || impl.value != 7 || impl.returnSite != body.utf8ByteSize ||
      native != body ++ "7;\n}\n" then throw .differentImplementation
  if r.trials != [⟨false,false,false,some 7⟩,⟨false,true,false,none⟩,
                  ⟨true,false,false,some 7⟩,⟨true,true,true,some 7⟩] then throw .differentTrials
  if !methods.contains a.selected.method then throw .unknownMethod
  let t ← CheckedInput.require .differentTrials (r.trials.find? (fun v => v.loaded == a.selected.loaded && v.requested == a.selected.requested))
  return ⟨t,a.selected.method == "colour"⟩

def inspectWeakness (native cr : String) (r : Report) (source sr rr : String) (a : Review) : Except Error Observation := do
  let entry ← inspectEntry native cr r source sr rr a
  let q ← CheckedInput.require .missingRequirement a.requirement
  if q.libraryRevision != r.libraryRevision || q.nativeRevision != cr ||
      q.symbol != r.implementation.symbol || q.field != "return" then throw .differentRequirement
  let mandatory ← CheckedInput.require .unknownRequirement q.required
  let security ← CheckedInput.require .unknownSecurityRelevance q.securityRelevant
  let value ← CheckedInput.require .unknownExpectedValue q.expected
  let downstream := mandatory && security && (r.implementation.value != value)
  return ⟨true,entry.crossed,entry.implemented,downstream,entry.crossed && entry.trial.result == some r.implementation.value⟩

def crossingRule (native cr : String) : SourceInspection.Rule Report Review Error Entry where
  inspect := inspectEntry native cr
  meaning e := e.crossed = true
  decideMeaning _ := inferInstance

def weaknessRule (native cr : String) : SourceInspection.Rule Report Review Error Observation where
  inspect := inspectWeakness native cr
  meaning e := DirectUseOfUnsafeJNI e.model () use
  decideMeaning _ := inferInstance

end CWE.JNI.Source
