import Vulnology.Theories.Material
import Vulnology.CWE.BeanDeviceGuidelines
import Vulnology.CWE.JavaSelectedCall
import Vulnology.Theories.SourcePolicy
import Vulnology.Theories.SourceInspectionRule

namespace CWE.BeanDevice.Java

open JavaObjectMethod

/-- For receiver-dependent calls the review identifies what this particular
receiver delivers in the selected deployment, at the selected source site. -/
inductive Origin where | attachedKeyboardEvent | syntheticEvent | fileStream | memoryStream
  deriving DecidableEq, Lean.FromJson

structure Receiver where
  site : Nat
  target : Calls.ExactSignature
  origin : Origin
  deriving Lean.FromJson

structure Review extends Calls.Selection where
  scope : SourcePolicy.Scope
  component : Option EnterpriseCalls.Component
  governingText : Option CallerSpecification.Standard
  standardApplies : Option Bool
  receiver : Option Receiver
  deriving Lean.FromJson

inductive Error where
  | selection (reason : Calls.SelectionError) | wrongScope | unknownComponent | missingText | unsupportedText
  | unknownApplicability | unsupportedCall | missingReceiver | otherReceiver | wrongOrigin | unexpectedReceiver
  deriving DecidableEq

private def guideline (a : Review) : Except Error Guideline :=
  EnterpriseBean.governingGuideline .missingText .unsupportedText Guideline.catalogueQuotation.standard
    .catalogueQuotation .core40 a.governingText

private def provenance (a : Review) (site : Nat) (m : Calls.ExactSignature) : Except Error Origin := do
  let r ← CheckedInput.require .missingReceiver a.receiver
  if r.site != site || r.target != m then throw .otherReceiver
  return r.origin

private inductive Reading where | known (op : Operation) | event | stream

private def reading (m : Calls.ExactSignature) : Option Reading :=
  match m.owner,m.name,m.parameterTypes with
  | "java.awt.event.KeyEvent","getKeyChar",[] => some .event
  | "java.io.InputStream","read",[] => some .stream
  | "javax.swing.JOptionPane","showMessageDialog",["java.awt.Component","java.lang.Object"] =>
    some (.known ⟨.awtSwing,.displayOutput⟩)
  | "java.awt.image.BufferedImage","getRGB",["int","int"] => some (.known ⟨.awtSwing,.offscreenImage⟩)
  | "java.io.File","isFile",[] => some (.known ⟨.javaIO,.file⟩)
  | "java.io.File","list",[] => some (.known ⟨.javaIO,.directory⟩)
  | "java.io.File","getName",[] => some (.known ⟨.javaIO,.lexicalPath⟩)
  | "javax.sql.DataSource","getConnection",[] => some (.known ⟨.resourceManager,.managedConnection⟩)
  | _,_,_ => none

private def operation (site : Nat) (m : Calls.ExactSignature) (a : Review) : Except Error Operation := do
  match ← CheckedInput.require .unsupportedCall (reading m) with
  | .known op =>
    if a.receiver.isSome then throw .unexpectedReceiver
    return op
  | .event =>
    match ← provenance a site m with
    | .attachedKeyboardEvent => return ⟨.awtSwing,.keyboardInput⟩
    | .syntheticEvent => return ⟨.awtSwing,.syntheticEvent⟩
    | _ => throw .wrongOrigin
  | .stream =>
    match ← provenance a site m with
    | .fileStream => return ⟨.javaIO,.file⟩
    | .memoryStream => return ⟨.javaIO,.memoryStream⟩
    | _ => throw .wrongOrigin

def inspect (r : Calls.Report) (source sr rr : String) (a : Review) :
    Except Error (Observation Calls.ExactSignature) := do
  let (site,target) ← (a.toSelection.resolve r source sr rr).mapError .selection
  if a.scope.language != "java" || a.scope.revision != sr || a.scope.callable != r.method.owner ++ "." ++ r.method.name then
    throw .wrongScope
  return ⟨⟨(),site,target⟩,← CheckedInput.require .unknownComponent a.component,← guideline a,
    ← CheckedInput.require .unknownApplicability a.standardApplies,← operation site target a⟩

def rule (k : Kind) : SourceInspection.Rule Calls.Report Review Error (Observation Calls.ExactSignature) where
  inspect := inspect
  meaning e := e.model.violation k (e.spec false) e.use
  decideMeaning _ := inferInstance

end CWE.BeanDevice.Java
