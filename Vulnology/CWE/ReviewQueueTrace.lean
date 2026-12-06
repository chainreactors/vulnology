import Vulnology.Theories.Material
import Vulnology.CWE.FiniteOutputLaw
import Vulnology.Theories.Decimal
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonSourceSpan

namespace CWE.ReviewQueue

structure Sites where
  draw : Nat
  select : Nat
  guard : Nat
  enqueue : Nat
  finish : Nat
  deriving Lean.FromJson

structure Trial where
  ticket : Nat
  requests : List Nat
  queued : List Nat
  trace : List Nat
  returned : Nat
  deriving Lean.FromJson

structure Invocation where
  bound : Nat
  slots : List Nat
  active : Bool
  deriving BEq, Lean.FromJson

structure Report extends Invocation where
  format : String
  source_sha256 : String
  python_sha256 : String
  entry : String
  entrySite : Nat
  sites : Sites
  divisorSpan : Option SourceByteSpan
  trials : List Trial
  deriving Lean.FromJson

structure Approval extends Invocation where
  sourceRevision : String
  reportRevision : String
  interpreter : String
  entry : String
  weights : List Nat
  deriving Lean.FromJson

structure Policy (Rule : Type) extends Approval where
  requirement : Option Rule
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | differentSource | differentReplay | differentInterpreter | differentInvocation
  | invalidSites | invalidGroup | invalidDomain | incompleteTrials | wrongDraw | wrongTrace
  | wrongReturn | wrongQueue | invalidWeights | missingRequirement | unsupportedThreshold
  deriving DecidableEq

private def selection (r : Report) (source : String) : Except Error (Nat → Nat) := do
  let s := r.sites
  let code := PythonSource.codeBetween source
  if !code 0 r.entrySite "def" || !SourceByteSpan.identifier source r.entrySite r.entry ||
      !code r.entrySite s.draw (r.entry ++ "(draw,bound,slots,active,queue):") ||
      !code s.draw s.select "ticket=draw(bound)" || !code s.guard s.enqueue "ifactive:" ||
      !code s.enqueue s.finish "queue.append(reviewer)" || !PythonSource.codeToEnd source s.finish "returnreviewer" ||
      !([(s.draw, "ticket"), (s.select, "reviewer"), (s.guard, "if"), (s.enqueue, "queue"), (s.finish, "return")].all
        fun (site, word) => SourceByteSpan.identifier source site word) then throw .invalidSites
  match r.divisorSpan with
  | none =>
    if !code s.select s.guard "reviewer=slots[ticket]" then throw .invalidSites
    return id
  | some span =>
    if !code s.select span.start_byte "reviewer=slots[ticket//" || !code span.end_byte s.guard "]" then
      throw .invalidSites
    let some raw := span.read source | throw .invalidGroup
    let some n := Decimal.parseNatural raw.toList | throw .invalidGroup
    if raw != toString n || n = 0 || n > 32 then throw .invalidGroup
    return (· / n)

structure Observation where
  law : FiniteRandomness.Law Nat
  queued : Bool

def observe (r : Report) (source sr rr : String) (p : Approval) : Except Error Observation := do
  if r.format != "witness-python-review-queue/1" then throw .wrongFormat
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || p.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || p.reportRevision != rr then throw .differentReplay
  if !SourceDigest.isSha256 p.interpreter || p.interpreter != r.python_sha256 then throw .differentInterpreter
  if r.entry != p.entry || r.toInvocation != p.toInvocation then throw .differentInvocation
  if r.bound = 0 || r.bound > 32 || r.slots.isEmpty || r.slots.length > 32 ||
      r.slots.any (· > 65535) then throw .invalidDomain
  let index ← selection r source
  if r.trials.map Trial.ticket != List.range r.bound then throw .incompleteTrials
  if p.weights.length != r.bound || p.weights.any (· > 65535) then throw .invalidWeights
  let s := r.sites
  let path := [s.draw, s.select, s.guard] ++ (if r.active then [s.enqueue] else []) ++ [s.finish]
  let tickets ← r.trials.mapM fun trial => do
    if trial.requests != [r.bound] then throw .wrongDraw
    if trial.trace != path then throw .wrongTrace
    if r.slots[index trial.ticket]? != some trial.returned then throw .wrongReturn
    if trial.queued != (if r.active then [trial.returned] else []) then throw .wrongQueue
    let some weight := p.weights[trial.ticket]? | throw .invalidWeights
    return (trial.returned, weight)
  if nonzero : 0 < (tickets.map Prod.snd).sum then
    return ⟨⟨tickets, nonzero⟩, r.active⟩
  else throw .invalidWeights

end CWE.ReviewQueue
