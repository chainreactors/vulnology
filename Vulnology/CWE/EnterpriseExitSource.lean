import Vulnology.Theories.Material
import Vulnology.CWE.JavaSelectedCall
import Vulnology.CWE.EnterpriseExit
import Vulnology.Theories.SourceInspectionRule

namespace CWE.EnterpriseExit.Java

open JavaObjectMethod

structure Review extends Calls.Selection where
  inEnterpriseApplication : Option Bool
  deriving Lean.FromJson

inductive Error where
  | selection (reason : Calls.SelectionError) | unknownDeployment
  deriving DecidableEq

def systemExit : Calls.ExactSignature := ⟨⟨"java.lang.System", "exit", 1⟩, ["int"]⟩

def rule : SourceInspection.Rule Calls.Report Review Error (EnterpriseInvocation Nat Calls.ExactSignature) where
  inspect r source sr rr a := do
    let (site, target) ← (a.toSelection.resolve r source sr rr).mapError .selection
    let included ← CheckedInput.require .unknownDeployment a.inEnterpriseApplication
    return ⟨site, target, included⟩
  meaning call := J2EEUseOfSystemExit call systemExit
  decideMeaning _ := inferInstance

end CWE.EnterpriseExit.Java
