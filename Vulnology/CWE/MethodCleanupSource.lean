import Vulnology.Theories.Material
import Vulnology.CWE.ObjectFinalization
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule

namespace CWE.MethodCleanup

structure Trial where
  readIncoming : Bool
  events : List (String × Nat)
  deriving Lean.FromJson

structure Report where
  format : String
  sourceRevision : String
  entry : String
  options : List String
  compiler : String
  driver : String
  trials : List Trial
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  compiler : String
  driver : String
  window : Option String
  routine : Option String
  readIncoming : Bool
  receiver : Nat
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentTool | differentMethod
  | differentBody | unknownWindow | unknownRoutine | unknownReceiver | missingTrial | invalidHistory
  deriving DecidableEq

def body : String := r#"class Mark;
void record(const Mark*, char);

class Mark final {
public:
    Mark() { record(this, 'C'); }
    Mark(const Mark&) = delete;
    Mark& operator=(const Mark&) = delete;
    void read() const { record(this, 'R'); }
    ~Mark() { record(this, 'D'); }
};

struct Shelf {
    static void visit(const Mark& incoming, bool readIncoming) {
        Mark local;
        if (readIncoming) incoming.read();
        local.read();
    }
};
"#

def Trial.eventsExpected (both : Bool) : List (String × Nat) :=
  [("C",0),("B",0),("C",1)] ++ (if both then [("R",0)] else []) ++
    [("R",1),("D",1),("E",0),("D",0)]

structure Evidence where
  history : ObjectFinalization Nat String
  receiver : Nat

def Evidence.violation (e : Evidence) : Prop :=
  ∃ i ∈ List.range e.history.actions.length, UseOfObjectWithoutInvokingDestructor e.history e.receiver i

instance (e : Evidence) : Decidable e.violation := by unfold Evidence.violation; infer_instance

def inspect (r : Report) (src sr rr : String) (a : Review) : Except Error Evidence := do
  if r.format != "witness-cpp-method-cleanup/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.sourceRevision != sr || a.scope.revision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.compiler || !SourceDigest.isSha256 r.driver || a.compiler != r.compiler ||
      a.driver != r.driver || r.options != ["-std=c++17"] then throw .differentTool
  if a.scope.language != "cpp" || r.entry != "Shelf::visit" || a.scope.callable != r.entry then throw .differentMethod
  if src != body then throw .differentBody
  if a.window != some "complete Shelf::visit activation including automatic destruction" then throw .unknownWindow
  if a.routine != some "Mark::~Mark" then throw .unknownRoutine
  if a.receiver > 1 then throw .unknownReceiver
  let [one,both] := r.trials | throw .missingTrial
  if one.readIncoming || !both.readIncoming then throw .missingTrial
  if !r.trials.all (fun t => t.events == Trial.eventsExpected t.readIncoming) then throw .invalidHistory
  let t := if a.readIncoming then both else one
  let within := (t.events.drop 2).takeWhile (fun e => e.1 != "E")
  let actions ← within.mapM fun e => match e.1 with
    | "C" => pure ObjectAction.other
    | "R" => pure (.access e.2)
    | "D" => pure (.invoke e.2 "Mark::~Mark")
    | _ => throw .invalidHistory
  return ⟨⟨actions, fun _ => ["Mark::~Mark"]⟩, a.receiver⟩

def rule : SourceInspection.Rule Report Review Error Evidence where
  inspect := inspect
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.MethodCleanup
