import Vulnology.Theories.Material
import Vulnology.CWE.ShortCircuitResume
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest

namespace CWE.ShortCircuit.Source

structure Sites where
  left : Nat
  right : Nat
  shown : Nat
  held : Nat
  deriving Lean.FromJson, DecidableEq

structure Run where
  first : Bool
  second : Bool
  before : List String
  after : List String
  trace : List Nat
  branch : String
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python_sha256 : String
  operator : String
  leftWrites : Bool
  rightWrites : Bool
  sites : Sites
  trials : List Run
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  pythonRevision : String
  admittedFirst : Option (List Bool)
  normalFirst : Option Bool
  tested : Option (List (Bool × Bool))
  selected : Option (Bool × Bool)
  expectedRight : Option Bool
  reviewFlagged : Option Bool
  permitted : Option (List Location)
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReport | differentRuntime | unsupportedOperator | differentLayout
  | differentTrials | differentTrace | differentProduct | differentBranch | unknownInputs | invalidInputs
  | unknownNormal | outsideDomain | unknownCoverage | invalidCoverage | unknownSelection | unknownExpectation
  | unknownReviewResult | unknownPolicy | invalidPolicy
  deriving DecidableEq

private def operand (name : String) (write : Bool) :=
  "def " ++ name ++ "(value, palette):\n" ++
  (if write then "    palette.append(\"" ++ name ++ "\")\n" else "") ++ "    return value\n\n\n"

private def layout (r : Report) (source : String) :=
  let guard := operand "left" r.leftWrites ++ operand "right" r.rightWrites ++
    "def choose(first, second, palette):\n    if "
  let rhs := guard ++ "left(first, palette) " ++ r.operator ++ " "
  let yes := rhs ++ "right(second, palette):\n        "
  let no := yes ++ "return \"show\"\n    "
  source == no ++ "return \"hold\"\n" &&
    r.sites == ⟨guard.utf8ByteSize,rhs.utf8ByteSize,yes.utf8ByteSize,no.utf8ByteSize⟩

private def Run.check (t : Run) (r : Report) (op : Operator) : Except Error Trial := do
  let rhs := !(op.stops t.first)
  let shown := if rhs then t.second else t.first
  let result := if shown then r.sites.shown else r.sites.held
  let called := if rhs then [r.sites.left,r.sites.right,result] else [r.sites.left,result]
  if t.trace != called then throw .differentTrace
  if t.branch != (if shown then "show" else "hold") then throw .differentBranch
  let writes := (if r.leftWrites then ["left"] else []) ++ (if rhs && r.rightWrites then ["right"] else [])
  if !t.before.isEmpty || t.after != writes then throw .differentProduct
  let visited := t.trace.contains r.sites.right
  let nextSite := if visited then Location.right else if shown then .showBranch else .holdBranch
  return ⟨(t.first,t.second),if visited then some t.second else none,
    t.after.contains "left",t.after.contains "right",nextSite⟩

private def observe (r : Report) (src sr rr : String) (a : Review) : Except Error Observation := do
  if r.format != "witness-python-short-circuit/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.scope != ⟨"python",sr,"choose"⟩ then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.python_sha256 || a.pythonRevision != r.python_sha256 then throw .differentRuntime
  let op ← match r.operator with
    | "or" => pure Operator.disjunction
    | "and" => pure Operator.conjunction
    | _ => throw .unsupportedOperator
  if !layout r src then throw .differentLayout
  if r.trials.map (fun t => (t.first,t.second)) != [(false,false),(false,true),(true,false),(true,true)] then
    throw .differentTrials
  let rows ← r.trials.mapM (fun row => row.check r op)
  let inputs ← CheckedInput.require .unknownInputs a.admittedFirst
  if inputs.isEmpty || !inputs.Nodup then throw .invalidInputs
  return ⟨op,rows.filter fun t => inputs.contains t.input.1⟩

private def normal (b : Observation) (a : Review) : Except Error Bool := do
  let n ← CheckedInput.require .unknownNormal a.normalFirst
  if !(b.trials.any fun t => t.input.1 == n) then throw .outsideDomain
  return n

private def selected (b : Observation) (a : Review) : Except Error Trial := do
  let key ← CheckedInput.require .unknownSelection a.selected
  CheckedInput.require .outsideDomain (b.trials.find? fun t => t.input == key)

def effectRule : SourceInspection.Rule Report Review Error Observation where
  inspect := observe
  meaning := Observation.meaning
  decideMeaning _ := inferInstance

def maskRule : SourceInspection.Rule Report Review Error (Observation × Bool) where
  inspect r src sr rr a := do
    let b ← observe r src sr rr a
    return (b,← normal b a)
  meaning pair := pair.1.masked pair.2
  decideMeaning _ := inferInstance

structure Testing where
  observed : Observation
  normalFirst : Bool
  tested : List (Bool × Bool)
  selected : Trial
  expected : Bool
  flagged : Bool

def missedRule : SourceInspection.Rule Report Review Error Testing where
  inspect r src sr rr a := do
    let b ← observe r src sr rr a
    let n ← normal b a
    let t ← selected b a
    let tested ← CheckedInput.require .unknownCoverage a.tested
    if !tested.Nodup || !(tested.all fun key => b.trials.any fun row => row.input == key) then throw .invalidCoverage
    return ⟨b,n,tested,t,← CheckedInput.require .unknownExpectation a.expectedRight,
      ← CheckedInput.require .unknownReviewResult a.reviewFlagged⟩
  meaning e := e.observed.missed e.normalFirst e.tested e.selected e.expected e.flagged
  decideMeaning _ := inferInstance

def resumeRule : SourceInspection.Rule Report Review Error (Trial × List Location) where
  inspect r src sr rr a := do
    let b ← observe r src sr rr a
    let t ← selected b a
    let permitted ← CheckedInput.require .unknownPolicy a.permitted
    if !permitted.Nodup then throw .invalidPolicy
    return (t,permitted)
  meaning pair := IncorrectControlFlowScoping (pair.1.resume pair.2).model ()
  decideMeaning pair := decidable_of_iff _ (resume_iff pair.1 pair.2).symm

end CWE.ShortCircuit.Source
