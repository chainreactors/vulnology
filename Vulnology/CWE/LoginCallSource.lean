import Vulnology.Theories.Material
import Vulnology.CWE.LoginCallContext
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceByteSpan
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.ClangReturnCall

namespace CWE.LoginCall.C

structure Build where
  compiler : String
  header : String
  driver : String
  binary : String
  deriving DecidableEq, Lean.FromJson

structure Invocation where
  sequence : Nat
  phase : String
  operation : String
  caller : Nat
  live : Nat
  deriving DecidableEq, Lean.FromJson

structure Trial extends Invocation where
  status : Nat
  own : Bool
  separate : Bool
  deriving Lean.FromJson

structure Report extends Build where
  format : String
  source_sha256 : String
  calls : List ClangSource.ReturnCall
  nativeError : Nat
  unavailableError : Nat
  trials : List Trial
  deriving Lean.FromJson

structure Lifetime where
  sequence : Nat
  binary : String
  callers : Option (List Nat)
  deriving Lean.FromJson

structure Review where
  scope : SourcePolicy.Scope
  reportRevision : String
  build : Build
  nativeError : Nat
  unavailableError : Nat
  selected : Option Invocation
  lifetime : Option Lifetime
  deriving Lean.FromJson

inductive Error where
  | source | report | build | calls | status | inventory | buffers | unknownSelection | differentCaller
  | unknownLifetime | differentLifetime | unknownThreads | differentThreads
  deriving DecidableEq

private def sites : List ClangSource.ReturnCall :=
  [⟨"edition_shared_login",27,"getlogin","char *(void)",67,[],[]⟩,
   ⟨"edition_buffered_login",86,"getlogin_r","int (char *, size_t)",150,[115,129],[161,168]⟩]

private def schedule : List Invocation :=
  [⟨1,"before","shared",0,1⟩,⟨2,"worker","buffered",1,2⟩,⟨3,"parked","shared",0,2⟩,
   ⟨4,"owned","buffered",0,2⟩,⟨5,"unavailable","shared",0,2⟩,⟨6,"empty","buffered",0,2⟩,
   ⟨7,"after","shared",0,1⟩]

def rule : SourceInspection.Rule Report Review Error Observation where
  inspect r src sr rr a := do
    if r.format != "witness-c-login-context/1" || r.source_sha256 != sr ||
        sr != "78ee4cfa783ccec2d811a6f9414fc2ca62ac119cecca007eb51d13bb5a27686a" ||
        a.scope.language != "c" || a.scope.revision != sr then throw .source
    if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .report
    if r.toBuild != a.build || ![r.compiler,r.header,r.driver,r.binary].all SourceDigest.isSha256 then throw .build
    let [shared,buffered] := r.calls | throw .calls
    if r.calls != sites || !shared.bound src [] || !buffered.bound src ["label","length"] then throw .calls
    if r.nativeError == 0 || r.unavailableError == 0 || (r.nativeError,r.unavailableError) != (a.nativeError,a.unavailableError)
      then throw .status
    if r.trials.map Trial.toInvocation != schedule then throw .inventory
    for t in r.trials do
      if t.status != (if t.phase == "empty" then r.nativeError else if t.phase == "unavailable" then r.unavailableError else 0)
        then throw .status
      if t.own != (t.operation == "buffered") || t.separate != (t.own && t.caller == 0) then throw .buffers
    let selected ← CheckedInput.require .unknownSelection a.selected
    let t ← CheckedInput.require .unknownSelection (r.trials.find? (fun t => t.toInvocation == selected))
    let (entry,operation) ← match t.operation with
      | "shared" => pure ("edition_shared_login",Operation.getlogin)
      | "buffered" => pure ("edition_buffered_login",Operation.getlogin_r)
      | _ => throw .calls
    if a.scope.callable != entry then throw .differentCaller
    let life ← CheckedInput.require .unknownLifetime a.lifetime
    if life.sequence != t.sequence || life.binary != r.binary then throw .differentLifetime
    let ids ← CheckedInput.require .unknownThreads life.callers
    let expected ← match t.live with
      | 1 => pure [0]
      | 2 => pure [0,1]
      | _ => throw .differentThreads
    if ids != expected || !ids.contains t.caller then throw .differentThreads
    return ⟨some (operation,t.caller),ids⟩
  meaning e := UseOfGetloginInMultithreadedApplication e.context ()
  decideMeaning _ := inferInstance

end CWE.LoginCall.C
