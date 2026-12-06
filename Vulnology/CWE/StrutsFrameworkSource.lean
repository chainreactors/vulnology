import Vulnology.Theories.Material
import Vulnology.CWE.StrutsFrameworkUse
import Vulnology.CWE.StrutsConfigSource
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.ApplicationSource

structure DispatchReport where
  format : String
  source_sha256 : String
  validationRevision : String
  path : String
  key : String
  enabled : Bool
  validatedFields : List String
  jdk : String
  launcher : String
  inspector : String
  libraries : List String
  deriving Lean.FromJson

structure Project where
  config : Source.Project
  dispatch : DispatchReport
  dispatchRevision : String

structure Review where
  moduleReview : Source.Review
  dispatchRevision : String
  inspector : String
  sampleReachable : Option Bool
  otherFrameworks : Option (List String)
  deriving Lean.FromJson

inductive Error where
  | moduleError (reason : Source.Error) | differentReplay | differentRuntime | incompleteScope
  | unknownUse | unconfirmedInput | differentRoute | invalidResults
  deriving DecidableEq

structure Evidence where
  validated : Bool
  others : List String

def Evidence.application (e : Evidence) : FrameworkUse Bool String where
  inputSites := [true,false]
  validations automatic := if automatic then (if e.validated then ["Commons Validator"] else []) else e.others

def meaning (e : Evidence) := StrutsValidationFrameworkNotUsed e.application

def inspect (p : Project) (source sr rr : String) (a : Review) : Except Error Evidence := do
  let t ← (Source.observe p.config source sr rr a.moduleReview).mapError Error.moduleError
  let r := p.dispatch
  if r.format != "witness-struts-dispatch/1" || !SourceDigest.isSha256 p.dispatchRevision ||
      p.dispatchRevision != a.dispatchRevision || r.source_sha256 != sr || r.validationRevision != p.config.validationRevision then
    throw .differentReplay
  let components := p.config.receipt.components
  if r.jdk != p.config.receipt.jdk || components.head? != some r.launcher || r.libraries != components.drop 2 ||
      !SourceDigest.isSha256 r.inspector || r.inspector != a.inspector then throw .differentRuntime
  if a.moduleReview.reachablePaths != some [r.path] || a.moduleReview.manualKeys != some [] then throw .incompleteScope
  if a.sampleReachable != some true then throw .unconfirmedInput
  let others ← CheckedInput.require .unknownUse a.otherFrameworks
  if !others.Nodup || others.any String.isEmpty then throw .unknownUse
  let (route,b) ← (t.route a.moduleReview).mapError Error.moduleError
  if route.path != r.path || route.key != r.key || route.enabled != r.enabled then throw .differentRoute
  let [f] := b.candidates | throw .invalidResults
  if f.checks.isEmpty || !f.checks.all b.properties.contains then throw .invalidResults
  let expected := if route.enabled then f.checks else []
  if r.validatedFields.length != expected.length || !r.validatedFields.Nodup ||
      !r.validatedFields.all expected.contains then throw .invalidResults
  return ⟨!r.validatedFields.isEmpty,others⟩

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect := inspect
  meaning := meaning
  decideMeaning e := by
    unfold meaning StrutsValidationFrameworkNotUsed Evidence.application
    infer_instance

end CWE.Struts.ApplicationSource
