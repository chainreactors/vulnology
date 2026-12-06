import Vulnology.Theories.Material
import Vulnology.CWE.JavaSelectedCall
import Vulnology.CWE.WebThreadManagement
import Vulnology.Theories.SourceInspectionRule

namespace CWE.WebThreads.Java

open JavaObjectMethod

structure Review extends Calls.Selection where
  inEnterpriseWebApplication : Option Bool
  deriving Lean.FromJson

inductive Error where
  | selection (reason : Calls.SelectionError) | unknownDeployment | unsupportedOperation
  deriving DecidableEq

private def operation (target : Calls.ExactSignature) : Except Error Operation :=
  match target.owner, target.name, target.parameterTypes with
  | "java.lang.Thread", "start", [] | "java.lang.Thread", "setPriority", ["int"] => .ok .manage
  | "java.lang.Thread", "getName", [] => .ok .inspect
  | "java.lang.Runnable", "run", [] => .ok .ordinaryCall
  | _, _, _ => .error .unsupportedOperation

def rule : SourceInspection.Rule Calls.Report Review Error (Invocation Unit Nat Calls.ExactSignature) where
  inspect r source sr rr a := do
    let (site, target) ← (a.toSelection.resolve r source sr rr).mapError .selection
    let web ← CheckedInput.require .unknownDeployment a.inEnterpriseWebApplication
    return ⟨⟨(), site, target⟩, web, ← operation target⟩
  meaning := J2EEDirectUseOfThreads
  decideMeaning _ := inferInstance

end CWE.WebThreads.Java
