import Vulnology.Theories.Material
import Vulnology.CWE.MutableHandoff
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.PythonIdentifier

namespace CWE.MutableHandoff.Source

inductive Expression where | direct | shallow | independent | scalar
  deriving Lean.FromJson

private def Expression.spelling (state : String) : Expression → String
  | .direct => state
  | .shallow => state ++ ".copy()"
  | .independent => "[" ++ state ++ "[0].copy()]"
  | .scalar => state ++ "[0][0]"

/-- The input is one outer list containing one inner list of integers. A
fresh list receives the next ordinal on first observation, outermost first. -/
private def Expression.objects (fresh : Nat) : Expression → List Nat × Nat
  | .direct => ([0, 1], fresh)
  | .shallow => ([fresh, 1], fresh + 1)
  | .independent => ([fresh, fresh + 1], fresh + 2)
  | .scalar => ([], fresh)

structure Site where
  site : Nat
  expression : Expression
  deriving Lean.FromJson

structure Observation where
  site : Nat
  writable : List Nat
  deriving Lean.FromJson

structure Report where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  argumentSite : Option Site
  returnSite : Site
  original : List Nat
  calls : List Observation
  completion : Observation
  deriving Lean.FromJson

inductive Recipient where | callback | caller
  deriving DecidableEq, Lean.FromJson

private def recipientFor : Channel → Recipient
  | .argument => .callback
  | .returned => .caller

structure Approval where
  scope : SourcePolicy.Scope
  reportRevision : String
  recipient : Recipient
  untrusted : Option Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | missingApproval | differentSource | differentReport
  | differentScope | wrongRecipient | unknownTrust | invalidSource | wrongOriginal | wrongCallCount
  | wrongSite (expected : Nat) | wrongObjects (site : Nat)
  deriving DecidableEq

private def Report.checkSource (r : Report) (source : String) : Except Error Unit := do
  let [state, receive] := r.parameters | throw .invalidSource
  if state == receive || !(r.entry :: r.parameters).all PythonSource.identifier then throw .invalidSource
  let header := "def " ++ r.entry ++ "(" ++ state ++ ", " ++ receive ++ "):\n"
  let mut body := ""
  if let some arg := r.argumentSite then
    if arg.site != header.utf8ByteSize + 4 then throw .invalidSource
    body := "    " ++ receive ++ "(" ++ arg.expression.spelling state ++ ")\n"
  let start := header ++ body
  if r.returnSite.site != start.utf8ByteSize + 4 ||
      source != start ++ "    return " ++ r.returnSite.expression.spelling state ++ "\n" then throw .invalidSource

private def Site.check (s : Site) (observed : Observation) (fresh : Nat) : Except Error Nat := do
  if observed.site != s.site then throw (.wrongSite s.site)
  let (objects, nextId) := s.expression.objects fresh
  if observed.writable != objects then throw (.wrongObjects s.site)
  return nextId

private def Report.delivery (r : Report) (q : Channel) : Except Error (Delivery Recipient Nat) := do
  if r.original != [0, 1] then throw .wrongOriginal
  let (arg, fresh) ← match r.argumentSite, r.calls with
    | none, [] => pure (none, 2)
    | some s, [call] => do
      let nextId ← s.check call 2
      pure (some call, nextId)
    | _, _ => throw .wrongCallCount
  let _ ← r.returnSite.check r.completion fresh
  let observed := match q with | .argument => arg | .returned => some r.completion
  match observed with
  | none => return ⟨q, none, r.original, []⟩
  | some o => return ⟨q, some (recipientFor q), r.original, o.writable⟩

def inspectDelivery (q : Channel) (r : Report) (source sr rr : String) (approval : Option Approval) :
    Except Error (Delivery Recipient Nat × Approval) := do
  if r.format != "witness-python-mutable-handoff/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  let a ← CheckedInput.require .missingApproval approval
  if r.source_sha256 != sr || a.scope.revision != sr then throw .differentSource
  if a.reportRevision != rr then throw .differentReport
  if a.scope.language != "python" || a.scope.callable != r.entry then throw .differentScope
  if a.recipient != recipientFor q then throw .wrongRecipient
  r.checkSource source
  return (← r.delivery q, a)

end CWE.MutableHandoff.Source
