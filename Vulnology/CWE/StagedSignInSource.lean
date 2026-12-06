import Vulnology.Theories.Material
import Vulnology.CWE.PrimaryPasswordAuthentication
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest

namespace CWE.StagedSignInSource

open AuthenticationMethodUse (Role)

/-- Verifier identities come from the approved callback bindings for one invocation. -/
inductive Method where | password | device
  deriving DecidableEq, Lean.FromJson

structure Invocation where
  enabled : Bool
  primary : Method
  additional : Option Method
  primaryResult : Bool
  additionalResult : Option Bool
  deriving DecidableEq, Lean.FromJson

structure Call where
  site : Nat
  method : Method
  answer : Bool
  deriving DecidableEq, Lean.FromJson

structure Report extends Invocation where
  format : String
  source_sha256 : String
  python : String
  python_sha256 : String
  entry : String
  parameters : List String
  entrySite : Nat
  primarySite : Nat
  additionalSite : Nat
  calls : List Call
  decision : Bool
  deriving Lean.FromJson

inductive Error where
  | wrongFormat | missingInterpreter | wrongSource | wrongInvocation
  | invalidSites | inconsistentAdditional | wrongTrace | wrongDecision
  deriving DecidableEq

abbrev Trace := List (Role × Method)

def passwordPrimary (calls : Trace) : Prop :=
  PasswordPrimaryAuthentication (AuthenticationMethodUse.ofCalls (· = Method.password)
    (fun _ : Unit => True) (fun _ => calls)) ()

private def sitesMatch (r : Report) (source : String) : Bool := Id.run do
  let [enabled, primary, additional] := r.parameters | return false
  if [enabled, primary, additional].eraseDups.length != 3 then return false
  return r.entrySite < r.primarySite && r.primarySite < r.additionalSite &&
    SourceByteSpan.identifier source r.entrySite r.entry &&
    SourceByteSpan.identifier source r.primarySite primary &&
    SourceByteSpan.identifier source r.additionalSite additional

/-- The host runs the admitted Python AST. Check both completed verifier calls
and the final decision against the independently supplied callback bindings. -/
def inspect (r : Report) (source revision entry : String) (attempt : Invocation) : Except Error Trace := do
  if r.format != "witness-python-staged-sign-in/1" then throw .wrongFormat
  if r.python.isEmpty || !SourceDigest.isSha256 r.python_sha256 then throw .missingInterpreter
  if r.source_sha256 != revision || r.entry != entry then throw .wrongSource
  if r.toInvocation != attempt then throw .wrongInvocation
  if !sitesMatch r source then throw .invalidSites
  let second : List Call ← match attempt.additional, attempt.additionalResult with
    | none, none => pure []
    | some method, some answer => pure [⟨r.additionalSite, method, answer⟩]
    | _, _ => throw .inconsistentAdditional
  let stages : List (Role × Call) := if !attempt.enabled then [] else
    [(.primary, ⟨r.primarySite, attempt.primary, attempt.primaryResult⟩)] ++
      (if attempt.primaryResult then second.map (fun c => (.additional, c)) else [])
  if r.calls != stages.map Prod.snd then throw .wrongTrace
  if r.decision != (attempt.enabled && attempt.primaryResult && attempt.additionalResult.all id) then
    throw .wrongDecision
  return stages.map (fun (role, call) => (role, call.method))

end CWE.StagedSignInSource
