import Vulnology.Theories.Material
import Vulnology.CWE.WebResourceAuthorization
import Vulnology.CWE.ServletDescriptor
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput

namespace CWE.WebResourceAuthorization.Servlet

open ServletDescriptor (Resource Report Selected)

structure Request where
  deployment : String
  actor : String
  context : String
  resource : Resource
  deriving DecidableEq, Lean.FromJson

structure Policy where
  request : Request
  target : Target
  inScope : Bool
  restricted : Bool
  required : Bool
  entitled : Bool
  deriving Lean.FromJson

inductive Disposition where | absent | allow | deny
  deriving Lean.FromJson

structure Layer where
  id : String
  disposition : Disposition
  deriving Lean.FromJson

inductive Composition where | allApplicable | other
  deriving Lean.FromJson

structure Enforcement where
  request : Request
  descriptorActive : Option Bool
  composition : Option Composition
  callerRoles : Option (List String)
  /-- The host attests this is the complete set of additional enforcement
  layers for this request. An explicit empty set is a review result. -/
  completeLayerIds : Option (List String)
  layers : List Layer
  effective : Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  validatorRevision : String
  request : Request
  policy : Option Policy
  enforcement : Option Enforcement
  deriving Lean.FromJson

inductive Error where
  | descriptor (reason : ServletDescriptor.Error)
  | unknownPolicy | unknownEnforcement | differentRequest | inactiveDescriptor
  | unknownComposition | unsupportedComposition
  | unknownRoles | ambiguousRoles | unclosedLayers | inconsistentLayers
  deriving DecidableEq

private def declared (selected : Selected) (e : Enforcement) : Except Error Disposition := do
  let .covered constraint := selected | return .absent
  let some required := constraint.authorizedRoles | return .absent
  if required.isEmpty then return .deny
  let roles ← CheckedInput.require .unknownRoles e.callerRoles
  if roles.eraseDups != roles then throw .ambiguousRoles
  return if required.any roles.contains then .allow else .deny

/-- Conjunctive enforcement on the selected request. Denial is binding, an
absent layer contributes no decision, and a grant requires a real check. -/
private def combined (decisions : List Disposition) : Option Bool :=
  decisions.foldl (fun acc d => match d with
    | .absent => acc
    | .allow => some (acc != some false)
    | .deny => some false) none

def assessment : SourceInspection.Rule Report Review Error Assessment where
  inspect r source sr rr a := do
    let selected ← (r.select source sr rr a.sourceRevision a.reportRevision a.validatorRevision
      a.request.deployment a.request.resource).mapError Error.descriptor
    let policy ← CheckedInput.require .unknownPolicy a.policy
    let e ← CheckedInput.require .unknownEnforcement a.enforcement
    if a.request.actor.isEmpty || a.request.context.isEmpty || policy.request != a.request || e.request != a.request then throw .differentRequest
    if e.descriptorActive != some true then throw .inactiveDescriptor
    match ← CheckedInput.require .unknownComposition e.composition with
    | .other => throw .unsupportedComposition
    | .allApplicable => pure ()
    let ids ← CheckedInput.require .unclosedLayers e.completeLayerIds
    let supplied := e.layers.map (·.id)
    if ids.any (fun id => id.isEmpty || id == "servlet") || ids.eraseDups != ids ||
        supplied.eraseDups != supplied || supplied.length != ids.length || !ids.all supplied.contains then
      throw .inconsistentLayers
    let container ← declared selected e
    return ⟨some policy.target, policy.restricted, policy.inScope, policy.required, policy.entitled,
      combined (container :: e.layers.map (·.disposition)), e.effective⟩
  meaning e := DirectRequest e.model ()
  decideMeaning _ := inferInstance

end CWE.WebResourceAuthorization.Servlet
