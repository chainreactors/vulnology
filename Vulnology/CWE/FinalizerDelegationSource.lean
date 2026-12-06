import Vulnology.Theories.Material
import Vulnology.CWE.FinalizerJavaReview
import Vulnology.CWE.JavaCallSites
import Vulnology.CWE.FinalizerDelegation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.FinalizerJava

open JavaObjectMethod

structure Invocation extends Calls.Call where
  receiver : SourceByteSpan
  directSuper : Bool
  deriving Lean.FromJson

structure DelegationReport extends Header where
  invocations : List Invocation
  deriving Lean.FromJson

structure DelegationReview extends Review where
  finalizerSites : List Nat
  deriving Lean.FromJson

def delegation : SourceInspection.Rule DelegationReport DelegationReview Error (FinalizerDelegation Nat) where
  inspect r source sr rr a := do
    let calls : Calls.Report := ⟨r.toHeader, r.invocations.map Invocation.toCall⟩
    let _ ← (calls.checked "witness-java-finalizer-declaration/1" source sr rr (some a.toApproval)).mapError Error.compiler
    a.checkProduct r.method
    if r.invocations.map (·.site) != a.finalizerSites then throw .differentCalls
    let mut parents := []
    for invocation in r.invocations do
      let span := invocation.receiver
      if invocation.target.name != "finalize" || !r.body.containsSpan span || span.end_byte > invocation.site then
        throw .invalidReceiver
      let spelling ← CheckedInput.require .invalidReceiver (span.read source)
      if invocation.directSuper != (spelling == "super") then throw .invalidReceiver
      if invocation.directSuper && invocation.target.role == .finalizer then
        parents := invocation.site :: parents
    return ⟨r.method.role == .finalizer, parents.reverse⟩
  meaning := FinalizerWithoutSuperFinalize
  decideMeaning _ := inferInstance

end CWE.FinalizerJava
