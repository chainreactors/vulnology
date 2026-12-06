import Vulnology.Theories.Material
import Vulnology.CWE.Impersonation
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.SourceDigest
import Vulnology.Theories.CheckedInput

namespace CWE.Impersonation.Configuration

structure Report where
  format : String
  source_sha256 : String
  readerRevision : String
  «section» : String
  declaration : String
  setting : Option Bool
  xpathResult : String
  deriving Lean.FromJson

structure Occurrence where
  application : String
  request : String
  operation : String
  deriving Lean.FromJson, BEq

structure Deployment extends Occurrence where
  sourceRevision : String
  applied : Bool
  inherited : Option Bool
  deriving Lean.FromJson

structure IdentitySelection extends Occurrence where
  process : String
  subject : String
  origin : String
  deriving Lean.FromJson

structure CapabilityReview extends Occurrence where
  process : String
  subject : String
  capability : String
  domain : String
  processHas : Option Bool
  tokenHas : Option Bool
  necessary : Option Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  readerRevision : String
  scope : String
  context : Occurrence
  capability : String
  deployment : Option Deployment
  identity : Option IdentitySelection
  rights : Option CapabilityReview
  deriving Lean.FromJson

inductive Error where
  | wrongSource | wrongReport | wrongReader | wrongSection | invalidDeclaration | unobservedDeployment
  | unknownContext | unknownDeployment | differentDeployment | notApplied | unknownInheritedSetting
  | unknownIdentity | differentIdentity | invalidSelection | inconsistentSetting
  | unknownRights | differentRights | differentPrincipal | differentCapability | unknownDomain
  | unknownTokenRight | unknownProcessRight | unknownRequirement | inconsistentRights
  deriving DecidableEq, Repr

def localSetting (r : Report) (source sr rr : String) (a : Review) : Except Error (Option Bool) := do
  if !SourceDigest.isSha256 sr || sr != r.source_sha256 || sr != a.sourceRevision then throw .wrongSource
  if !SourceDigest.isSha256 rr || rr != a.reportRevision then throw .wrongReport
  if !SourceDigest.isSha256 r.readerRevision || r.readerRevision != a.readerRevision then throw .wrongReader
  if r.format != "witness-aspnet-identity/1" || r.«section» != "system.web/identity" then throw .wrongSection
  -- The offline host parser accepts whitespace variations. The checked proof
  -- fixtures bind four complete directive shapes; incomplete material is rejected.
  let body ← match r.declaration,r.setting,r.xpathResult with
    | "absent",none,"0|0|" => pure ""
    | "unspecified",none,"1|0|" => pure "<identity/>"
    | "explicit",some true,"1|1|true" => pure "<identity impersonate=\"true\"/>"
    | "explicit",some false,"1|1|false" => pure "<identity impersonate=\"false\"/>"
    | _,_,_ => throw .invalidDeclaration
  if source != ("<configuration>\n  <system.web>" ++ body ++ "</system.web>\n</configuration>\n") then throw .invalidDeclaration
  return r.setting

def resolve (r : Report) (source sr rr : String) (a : Review) : Except Error Scenario := do
  let localValue ← localSetting r source sr rr a
  if a.scope != "reviewed-scenario" then throw .unobservedDeployment
  let ctx := a.context
  if ctx.application.isEmpty || ctx.request.isEmpty || ctx.operation.isEmpty || a.capability.isEmpty then throw .unknownContext
  let d ← CheckedInput.require .unknownDeployment a.deployment
  if d.toOccurrence != ctx || d.sourceRevision != sr then throw .differentDeployment
  if !d.applied then throw .notApplied
  let effective ← match localValue with
    | some value => pure value
    | none => CheckedInput.require .unknownInheritedSetting d.inherited
  let t ← CheckedInput.require .unknownIdentity a.identity
  if t.toOccurrence != ctx then throw .differentIdentity
  if t.process.isEmpty || t.subject.isEmpty then throw .invalidSelection
  let (selected,configured) ← match t.origin with
    | "configuration-request" => do
      if !effective then throw .inconsistentSetting
      pure (true,true)
    | "independent-impersonation" => pure (true,false)
    | "process" => do
      if t.subject != t.process then throw .invalidSelection
      pure (false,false)
    | _ => throw .invalidSelection
  let cap ← CheckedInput.require .unknownRights a.rights
  if cap.toOccurrence != ctx then throw .differentRights
  if cap.subject != t.subject || cap.process != t.process then throw .differentPrincipal
  if cap.capability != a.capability then throw .differentCapability
  let domain ← match cap.domain with
    | "operating-system" => pure Domain.operatingSystem | "file-system" => pure Domain.fileSystem
    | "application" => pure Domain.application | _ => throw .unknownDomain
  let tokenHas ← CheckedInput.require .unknownTokenRight cap.tokenHas
  let processHas ← CheckedInput.require .unknownProcessRight cap.processHas
  if t.subject == t.process && tokenHas != processHas then throw .inconsistentRights
  let necessary ← CheckedInput.require .unknownRequirement cap.necessary
  return ⟨effective,selected,configured,tokenHas,processHas,necessary,domain⟩

def dotnet : SourceInspection.Rule Report Review Error Scenario where
  inspect := resolve
  meaning s := DotNetImpersonationEscalation s.model () .request ()
  decideMeaning s := decidable_of_iff _ s.host.symm

def aspnet : SourceInspection.Rule Report Review Error Scenario where
  inspect := resolve
  meaning s := AspNetIdentityImpersonation s.model () .request ()
  decideMeaning s := decidable_of_iff _ s.web.symm

end CWE.Impersonation.Configuration
