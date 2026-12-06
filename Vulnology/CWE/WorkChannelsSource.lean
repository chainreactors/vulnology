import Vulnology.Theories.Material
import Vulnology.CWE.WorkChannelEvidence
import Vulnology.Theories.PythonFunctionReceipt
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.WorkChannel.Python

open PythonSource.FunctionReceipt

structure Arm where
  channel : String
  worker : String
  gates : List String
  deriving Lean.FromJson

structure Trial where
  channel : String
  firstPass : Bool
  secondPass : Bool
  events : List String
  returned : List String
  deriving Lean.FromJson

structure Report extends Header where
  arms : List Arm
  transport : String
  observed : List String
  trials : List Trial
  deriving Lean.FromJson

structure Gate where
  callback : String
  guarantee : String
  deriving Lean.FromJson

structure Review extends Approval where
  primary : Option String
  purpose : Option Purpose
  primaryRequirements : Option (List String)
  comparison : Option (List String)
  comparisonMode : Option Comparison
  completeChannels : Option (List String)
  gates : List Gate
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | wrongTransport | invalidSource
  | unboundGate | incompleteTrials | wrongTrial (route : String) (first second : Bool)
  | unknownPrimary | unknownPurpose | unknownRequirements | unknownScale | unknownComparison | incompleteControls (route : String)
  | unknownProperty | incomparableLevels
  deriving DecidableEq

inductive Rule where | primary | alternate

def Rule.Facts : Rule → Type | .primary => Main | .alternate => Pair

def Rule.holds : (r : Rule) → r.Facts → Prop | .primary => Main.meaning | .alternate => Pair.meaning

def Rule.test : (r : Rule) → r.Facts → Bool | .primary => Main.test | .alternate => Pair.test

private theorem Rule.correct (r : Rule) (e : r.Facts) : r.test e = true ↔ r.holds e := by
  cases r with
  | primary => exact Main.correct e
  | alternate => exact Pair.correct e

private def Arm.source (a : Arm) (label : String) :=
  String.join (a.gates.map (fun g => "ifnot" ++ g ++ "(" ++ label ++ "):returnNone")) ++
    a.channel ++ ".put_nowait(" ++ label ++ ")return" ++ a.worker ++ "(" ++ a.channel ++ ".get_nowait())"

private def gateEvents (gates : List String) (first : String) (a b : Bool) : List String × Bool :=
  match gates with
  | [] => ([], true)
  | g :: rest =>
    let pass := if g == first then a else b
    let event := "check:" ++ g ++ ":blue:" ++ (if pass then "pass" else "hold")
    if !pass then ([event], false) else
      let (tail, accepted) := gateEvents rest first a b
      (event :: tail, accepted)

private def Arm.check (arm : Arm) (first : String) (t : Trial) : Except Error Unit := do
  let (checks, accepted) := gateEvents arm.gates first t.firstPass t.secondPass
  let delivery := ["send:" ++ arm.channel ++ ":blue", "receive:" ++ arm.channel ++ ":blue",
    "work:" ++ arm.worker ++ ":blue"]
  if t.events != checks ++ (if accepted then delivery else []) ||
      t.returned != (if accepted then [arm.worker ++ ":blue"] else []) then
    throw (.wrongTrial arm.channel t.firstPass t.secondPass)

private def scale (unknown : Error) (known : List String) (names : Option (List String)) : Except Error (List String) := do
  let approved ← CheckedInput.require unknown names
  if !approved.Nodup || !approved.all known.contains then throw .unknownProperty
  return approved

def inspect (rule : Rule) (r : Report) (src sr rr : String) (a : Review) : Except Error rule.Facts := do
  (r.toHeader.check "witness-python-work-channels/1" src sr rr a.toApproval).mapError Error.header
  let [q1,q2,flag,label,g1,g2,w1,w2] := r.parameters | throw .invalidSource
  let [left,right] := r.arms | throw .invalidSource
  if r.transport != "queue.Queue(1)" then throw .wrongTransport
  if [left.channel,right.channel] != [q1,q2] || !r.arms.all (fun arm => [w1,w2].contains arm.worker &&
      arm.gates.Nodup && arm.gates.all [g1,g2].contains) ||
      !PythonSource.codeToEnd src r.bodySite ("if" ++ flag ++ ":" ++ left.source label ++ "else:" ++ right.source label)
      then throw .invalidSource
  if !r.observed.Nodup || !r.observed.all [q1,q2].contains || r.observed.isEmpty then throw .incompleteTrials
  let choices := [(false,false),(false,true),(true,false),(true,true)]
  let expected := r.observed.flatMap fun ch => choices.map (fun (x,y) => (ch,x,y))
  if r.trials.map (fun t => (t.channel,t.firstPass,t.secondPass)) != expected then throw .incompleteTrials
  for t in r.trials do (if t.channel == q1 then left else right).check g1 t
  let name ← CheckedInput.require .unknownPrimary a.primary
  if ![q1,q2].contains name then throw .unknownPrimary
  let (main,alt) := if name == q1 then (left,right) else (right,left)
  let [x,y] := a.gates | throw .unboundGate
  if [x.callback,y.callback] != [g1,g2] || [x.guarantee,y.guarantee].any (fun s => s.toList.all Char.isWhitespace)
      then throw .unboundGate
  let known := [x.guarantee,y.guarantee]
  let held (arm : Arm) : Except Error (List String) := do
    let complete ← CheckedInput.require (.incompleteControls arm.channel) a.completeChannels
    if !complete.Nodup || !complete.all [q1,q2].contains || !complete.contains arm.channel ||
        !r.observed.contains arm.channel then throw (.incompleteControls arm.channel)
    return arm.gates.map fun g => if g == g1 then x.guarantee else y.guarantee
  let basis ← held main
  match rule with
  | .primary =>
    let purpose ← CheckedInput.require .unknownPurpose a.purpose
    return ⟨purpose, basis, ← scale .unknownRequirements known a.primaryRequirements⟩
  | .alternate =>
    let other ← held alt
    let level ← scale .unknownScale known a.comparison
    if level.isEmpty then throw .unknownScale
    let mode ← CheckedInput.require .unknownComparison a.comparisonMode
    let pair : Pair := ⟨main.worker == alt.worker, basis, other, level, mode⟩
    if pair.same && !pair.assessed then throw .incomparableLevels
    return pair

def assess (rule : Rule) (r src sr rr a) := (inspect rule r src sr rr a).map rule.test

theorem positive_iff (rule : Rule) (r src sr rr a) : assess rule r src sr rr a = .ok true ↔
    ∃ e, inspect rule r src sr rr a = .ok e ∧ rule.holds e :=
  CheckedAssessment.positive_iff _ _ _ rule.correct

theorem negative_iff (rule : Rule) (r src sr rr a) : assess rule r src sr rr a = .ok false ↔
    ∃ e, inspect rule r src sr rr a = .ok e ∧ ¬ rule.holds e :=
  CheckedAssessment.negative_iff _ _ _ rule.correct

theorem error_iff (rule : Rule) (r src sr rr a reason) : assess rule r src sr rr a = .error reason ↔
    inspect rule r src sr rr a = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.WorkChannel.Python
