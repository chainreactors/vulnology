import Vulnology.Theories.Material
import Vulnology.CWE.JavaCallSites

namespace CWE.JavaObjectMethod.Calls

structure Selection extends Approval where
  selectedSite : Option Nat
  selectedTarget : Option ExactSignature
  deriving Lean.FromJson

inductive SelectionError where
  | compiler (reason : Error) | missingSite | unknownSite | missingTarget | differentTarget
  deriving DecidableEq

def Selection.resolve (a : Selection) (r : Report) (source sr rr : String) :
    Except SelectionError (Nat × ExactSignature) := do
  let calls ← (r.checked "witness-java-calls/2" source sr rr (some a.toApproval)).mapError .compiler
  let exact ← calls.mapM fun call => do
    let target ← call.exactTarget.mapError .compiler
    pure (call.site, target)
  let site ← CheckedInput.require .missingSite a.selectedSite
  let target ← CheckedInput.lookupUnique .unknownSite .unknownSite site exact
  let approved ← CheckedInput.require .missingTarget a.selectedTarget
  if target != approved then throw .differentTarget
  return (site, target)

end CWE.JavaObjectMethod.Calls
