import Vulnology.Theories.Material
import Vulnology.Theories.PythonFunctionReceipt

namespace CWE.EditionSubmission
open PythonSource.FunctionReceipt

structure Sites where
  receive : Nat
  present : Nat
  absent : Nat
  check : Nat
  rejected : Nat
  write : Nat
  finish : Nat
  deriving Lean.FromJson

structure Trial where
  reference : Bool
  wire : String
  verify : Bool
  pinned : Bool
  trace : List Nat
  reads : List (Option String)
  writes : List String
  admitted : Option String
  effective : String
  deriving Lean.FromJson

structure Receipt extends Header where
  «local» : String
  sites : Sites
  carrier : String
  wire : String
  issued : String
  trials : List Trial
  deriving Lean.FromJson

structure Review extends Approval where
  carrier : String
  wire : String
  issued : String
  verify : Bool
  pinned : Bool
  fixed : Option Bool
  feasible : Option Bool
  untrusted : Option Bool
  web : Option Bool
  publicationCritical : Option Bool
  external : Option Bool
  deriving Lean.FromJson

inductive Error where
  | header (reason : PythonSource.FunctionReceipt.Error) | invalidSource | differentInvocation | invalidLabel
  | unknownCarrier | missingControls | wrongRead | wrongTrace | wrongCompletion | wrongPublication
  | missingPolicy (field : String)
  deriving DecidableEq

private def Receipt.program (r : Receipt) (src : String) : Bool := Id.run do
  let [issued,read,verify,pinned,publish] := r.parameters | return false
  let x := r.local
  let s := r.sites
  let code := PythonSource.codeBetween src
  return !(r.parameters.contains x) && r.bodySite == s.receive &&
    [(s.receive,x),(s.present,"if"),(s.absent,"return"),(s.check,"if"),(s.rejected,"return"),
     (s.write,publish),(s.finish,"return")].all (fun (site,name) => SourceByteSpan.identifier src site name) &&
    code s.receive s.present (x ++ "=" ++ read ++ "()") &&
    code s.present s.absent ("if" ++ x ++ "isNone:") && code s.absent s.check "returnNone" &&
    code s.check s.rejected ("if" ++ verify ++ "and" ++ x ++ "!=" ++ issued ++ ":") &&
    code s.rejected s.write "returnNone" &&
    code s.write s.finish (publish ++ "(" ++ issued ++ "if" ++ pinned ++ "else" ++ x ++ ")") &&
    PythonSource.codeToEnd src s.finish ("return" ++ x)

private def label (s : String) := !s.isEmpty && s.length ≤ 24 && s.toList.all (fun c => 'a' ≤ c && c ≤ 'z')

private def Trial.validate (t : Trial) (r : Receipt) (sep : String) : Except Error (Option String) := do
  let [offered] := t.reads | throw .wrongRead
  let expectedWire ← match offered with
    | none => pure "theme=paper"
    | some v => do
      if !label v then throw .invalidLabel
      pure ("theme=paper" ++ sep ++ "edition=" ++ v)
  let sourceWire := if t.reference then "theme=paper" ++ sep ++ "edition=" ++ r.issued else r.wire
  if t.wire != sourceWire || t.wire != expectedWire then throw .wrongRead
  let s := r.sites
  let (trace, admitted, writes, active) : List Nat × Option String × List String × String := match offered with
    | none => ([s.receive,s.present,s.absent], none, [], r.issued)
    | some v => if t.verify && v != r.issued then
        ([s.receive,s.present,s.check,s.rejected], none, [], r.issued)
      else
        let published := if t.pinned then r.issued else v
        ([s.receive,s.present,s.check,s.write,s.finish], some v, [published], published)
  if t.trace != trace then throw .wrongTrace
  if t.admitted != admitted then throw .wrongCompletion
  if t.writes != writes || t.effective != active then throw .wrongPublication
  return offered

/-- Two executions of the same policy. The reference submission supplies
the issued setting and the submitted one carries the reviewed wire value. -/
structure Publication where
  reference : Trial
  submitted : Trial
  offered : Option String
  cookie : Bool

def required (field : String) (v : Option Bool) : Except Error Bool :=
  CheckedInput.require (.missingPolicy field) v

def checkPublication (format : String) (r : Receipt) (src sr rr : String) (a : Review) : Except Error Publication := do
  (r.toHeader.check format src sr rr a.toApproval).mapError Error.header
  if !r.program src then throw .invalidSource
  if (r.issued,r.carrier,r.wire) != (a.issued,a.carrier,a.wire) then throw .differentInvocation
  if !label r.issued then throw .invalidLabel
  let sep ← match r.carrier with
    | "form" => pure "&"
    | "cookie" => pure "; "
    | _ => throw .unknownCarrier
  let modes := [true,false].flatMap fun reference => [false,true].flatMap fun verify =>
    [false,true].map fun pinned => (reference,verify,pinned)
  if r.trials.map (fun t => (t.reference,t.verify,t.pinned)) != modes then throw .missingControls
  let observed ← r.trials.mapM fun t => do return (t, ← t.validate r sep)
  let select := fun reference => CheckedInput.require .missingControls (observed.find? fun (t,_) =>
    t.reference == reference && t.verify == a.verify && t.pinned == a.pinned)
  let (trial,offered) ← select false
  let (baseline,_) ← select true
  return ⟨baseline,trial,offered,r.carrier == "cookie"⟩

def publication := checkPublication "witness-python-edition-submission/1"

end CWE.EditionSubmission
