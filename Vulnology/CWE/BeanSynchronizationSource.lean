import Vulnology.Theories.Material
import Vulnology.CWE.BeanSynchronization
import Vulnology.CWE.SynchronizedBlockSource
import Vulnology.Theories.JavaIdentifier
import Vulnology.Theories.SourcePolicy

namespace CWE.BeanSynchronization.Java

open JavaObjectMethod
open MonitorBlock.Source (Report)

inductive Form where | classBlock | receiverBlock | classMethod | receiverMethod | ordinary
  deriving DecidableEq, Lean.FromJson

structure Purpose where
  site : Nat
  form : Form
  first : String
  second : String
  deriving Lean.FromJson

structure Review extends MonitorBlock.Source.Review where
  scope : SourcePolicy.Scope
  component : Option EnterpriseCalls.Component
  concurrency : Option Concurrency
  governingText : Option CallerSpecification.Standard
  standardApplies : Option Bool
  purpose : Option Purpose
  deriving Lean.FromJson

inductive Error where
  | monitor (reason : MonitorBlock.Source.Error) | wrongScope | unsupportedMethod | unsupportedHeader
  | unsupportedBody | differentMonitor | unknownComponent | missingConcurrency | unexpectedConcurrency
  | missingText | unsupportedText | unknownApplicability | missingPurpose | unexpectedPurpose
  | differentPurpose | unknownInstance
  deriving DecidableEq

private def atBytes (src : String) (site : Nat) (text : String) :=
  (SourceByteSpan.mk site (site + text.utf8ByteSize)).read src == some text

private def header (r : Report) (src : String) : Except Error (Form × Nat) := do
  let m := r.method
  if m.arity != 0 || m.role != .ordinary || !JavaSource.identifier m.owner.toList true ||
      !JavaSource.identifier m.name.toList false then throw .unsupportedMethod
  if !atBytes src 0 ("final class " ++ m.owner ++ " {\n") then throw .unsupportedHeader
  let suffixText := m.name ++ "() {"
  if !atBytes src r.methodSite suffixText || r.body.start_byte != r.methodSite + suffixText.utf8ByteSize then
    throw .unsupportedHeader
  for (lead,form,offset) in [("\n    int ",Form.ordinary,0),("\n    synchronized int ",.receiverMethod,5),
                              ("\n    static synchronized int ",.classMethod,12)] do
    if r.methodSite ≥ lead.utf8ByteSize && atBytes src (r.methodSite - lead.utf8ByteSize) lead then
      return (form,if form = .ordinary then r.methodSite else r.methodSite - lead.utf8ByteSize + offset)
  throw .unsupportedHeader

private def observed (r : Report) (src : String) : Except Error (Form × Nat) := do
  let sig ← header r src
  let body ← CheckedInput.require .unsupportedBody (r.body.read src)
  let statement := " return 1; "
  match r.blocks with
  | [] =>
    if body != statement then throw .unsupportedBody
    return sig
  | [b] =>
    if sig.1 != .ordinary then throw .unsupportedBody
    let receiver ← CheckedInput.require .differentMonitor (b.monitor.read src)
    let form ← if receiver == "(this)" then pure .receiverBlock
      else if receiver == "(" ++ r.method.owner ++ ".class)" then pure .classBlock
      else throw .differentMonitor
    let lead := " synchronized "
    if body != lead ++ receiver ++ " {" ++ statement ++ "} " || b.site != r.body.start_byte + 1 ||
        b.monitor.start_byte != r.body.start_byte + lead.utf8ByteSize then throw .unsupportedBody
    return (form,b.site)
  | _ => throw .unsupportedBody

private def participants (form : Form) (site : Nat) (purpose : Option Purpose) : Except Error (Option (String × String)) := do
  if form = .ordinary then
    if purpose.isSome then throw .unexpectedPurpose
    return none
  let p ← CheckedInput.require .missingPurpose purpose
  if p.site != site || p.form != form then throw .differentPurpose
  if p.first.isEmpty || p.second.isEmpty then throw .unknownInstance
  return some (p.first,p.second)

def rule : SourceInspection.Rule Report Review Error (Observation Nat Form String) where
  inspect r src sr rr a := do
    let _ ← (MonitorBlock.Source.rule.inspect r src sr rr a.toReview).mapError .monitor
    if a.scope.language != "java" || a.scope.revision != sr ||
        a.scope.callable != r.method.owner ++ "." ++ r.method.name then throw .wrongScope
    let (form,site) ← observed r src
    let component ← CheckedInput.require .unknownComponent a.component
    if component = .enterpriseBean then
      if a.concurrency.isNone then throw .missingConcurrency
    else if a.concurrency.isSome then throw .unexpectedConcurrency
    let text ← EnterpriseBean.governingGuideline .missingText .unsupportedText Guideline.catalogueQuotation.standard
      Guideline.catalogueQuotation .core40 a.governingText
    return ⟨⟨(),site,form⟩,component,a.concurrency,text,← CheckedInput.require .unknownApplicability a.standardApplies,
      form != .ordinary,← participants form site a.purpose⟩
  meaning e := EJBUseOfSynchronizationPrimitives e (e.spec false)
  decideMeaning _ := inferInstance

end CWE.BeanSynchronization.Java
