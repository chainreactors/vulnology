import Vulnology.Theories.Material
import Vulnology.CWE.BeanClassLoader
import Vulnology.CWE.JavaSelectedCall
import Vulnology.Theories.SourceInspectionRule

namespace CWE.BeanClassLoader.Java

open JavaObjectMethod

structure CurrentLoader where
  site : Nat
  target : Calls.ExactSignature
  isCurrent : Bool
  deriving Lean.FromJson

structure Review extends Calls.Selection where
  component : Option EnterpriseCalls.Component
  governingText : Option CallerSpecification.Standard
  standardApplies : Option Bool
  currentLoader : Option CurrentLoader
  deriving Lean.FromJson

inductive Error where
  | selection (reason : Calls.SelectionError) | unknownComponent | missingText | unsupportedText
  | unknownApplicability | unsupportedCall | missingLoaderIdentity | wrongLoaderSite | unexpectedLoaderIdentity
  deriving DecidableEq

private def guideline (a : Review) : Except Error Guideline :=
  EnterpriseBean.governingGuideline .missingText .unsupportedText Guideline.catalogueQuotation.standard
    .catalogueQuotation .core40 a.governingText

private def operation (site : Nat) (target : Calls.ExactSignature) (identity : Option CurrentLoader) :
    Except Error Operation := do
  match target.owner, target.name, target.parameterTypes with
  | "java.lang.Thread", "getContextClassLoader", [] =>
    let loader ← CheckedInput.require .missingLoaderIdentity identity
    if loader.site != site || loader.target != target then throw .wrongLoaderSite
    return if loader.isCurrent then .obtainCurrent else .obtainOther
  | owner, name, params =>
    if identity.isSome then throw .unexpectedLoaderIdentity
    match owner, name, params with
    | "java.net.URLClassLoader", "newInstance", ["java.net.URL[]"] => return .create
    | "java.lang.Thread", "setContextClassLoader", ["java.lang.ClassLoader"] => return .setContext
    | "java.lang.System", "setOut", ["java.io.PrintStream"] => return .setOutputStream
    | "java.lang.Thread", "getName", [] => return .inspectName
    | _, _, _ => throw .unsupportedCall

def rule : SourceInspection.Rule Calls.Report Review Error (Observation Nat Calls.ExactSignature) where
  inspect r source sr rr a := do
    let (site,target) ← (a.toSelection.resolve r source sr rr).mapError .selection
    return ⟨⟨(),site,target⟩, ← CheckedInput.require .unknownComponent a.component, ← guideline a,
      ← CheckedInput.require .unknownApplicability a.standardApplies, ← operation site target a.currentLoader⟩
  meaning e := EJBUseOfClassLoader e (e.spec false)
  decideMeaning _ := inferInstance

end CWE.BeanClassLoader.Java
