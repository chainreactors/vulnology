import Vulnology.Theories.Material
import Vulnology.CWE.EjbDescriptor
import Vulnology.Theories.SourceInspectionRule
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.SourceDigest

namespace CWE.EJBDeployment.Descriptor

structure Member where
  method : Method
  owner : String
  effect : Option Effect
  deriving Lean.FromJson

inductive Membership where | everyone | member | nonmember
  deriving DecidableEq, Lean.FromJson

structure RoleBinding where
  name : String
  membership : Membership
  deriving Lean.FromJson

structure Authority where
  method : Method
  owner : String
  actor : String
  intended : Bool
  deriving Lean.FromJson

structure Review where
  sourceRevision : String
  reportRevision : String
  validatorRevision : String
  selected : Method
  member : Option Member
  roles : List RoleBinding
  actor : String
  authority : Option Authority
  deriving Lean.FromJson

inductive Error where
  | differentSource | differentReport | differentValidator | differentStandard | differentXML
  | unknownBean | unavailableView | missingMember | differentMember | unknownEffect
  | missingAuthority | differentAuthority | incompleteRoles | unassignedMethod
  deriving DecidableEq

private def selected (r : Report) (source sr rr : String) (a : Review) : Except Error Member := do
  if !SourceDigest.isSha256 sr || r.source_sha256 != sr || a.sourceRevision != sr then throw .differentSource
  if !SourceDigest.isSha256 rr || a.reportRevision != rr then throw .differentReport
  if !SourceDigest.isSha256 r.validatorRevision || a.validatorRevision != r.validatorRevision then throw .differentValidator
  if r.format != "witness-ejb-deployment/1" ||
      r.dtdRevision != "e8152fd1faf17a6eb10dfd12b0174375405f2017198c3d65abc165322286b4b7" then throw .differentStandard
  if source.utf8ByteSize > 32768 || !r.sourceMatches source then throw .differentXML
  if a.selected.bean != r.bean then throw .unknownBean
  let owner ← CheckedInput.require .unavailableView (match a.selected.view with | .Local => r.localView | .Remote => r.remote)
  let member ← CheckedInput.require .missingMember a.member
  if a.selected != member.method || owner != member.owner then throw .differentMember
  return member

def entity : SourceInspection.Rule Report Review Error PublishedMethod where
  inspect r source sr rr a := do
    let member ← selected r source sr rr a
    return ⟨member.method,true,true,← CheckedInput.require .unknownEffect member.effect⟩
  meaning := EntityBeanDeclaredRemote
  decideMeaning _ := inferInstance

structure Assignment where
  rights : Rights
  openToAll : Bool

def assignment (r : Report) (source sr rr : String) (a : Review) : Except Error Assignment := do
  let member ← selected r source sr rr a
  let policy ← CheckedInput.require .missingAuthority a.authority
  if a.actor.isEmpty || policy.actor != a.actor || policy.method != member.method || policy.owner != member.owner then
    throw .differentAuthority
  let names := a.roles.map (·.name)
  if names.eraseDups != names || !(r.roles.all names.contains) || !(names.all r.roles.contains) then throw .incompleteRoles
  let rules := r.permissions
  if !rules.grants.any (fun g => g.method.matches member.method) && !rules.exclusions.any (·.matches member.method) then
    throw .unassignedMethod
  let belongs := fun role => a.roles.any (fun b => b.name == role && b.membership != .nonmember)
  let publicRole := fun role => a.roles.any (fun b => b.name == role && b.membership == .everyone)
  return ⟨⟨member.method,true,rules.grantsTo member.method belongs,policy.intended⟩,rules.grantsTo member.method publicRole⟩

def permissions : SourceInspection.Rule Report Review Error Assignment where
  inspect := assignment
  meaning e := WeakEJBMethodPermissions e.rights
  decideMeaning _ := inferInstance

def unrestricted : SourceInspection.Rule Report Review Error Assignment where
  inspect := assignment
  meaning e := e.openToAll = true
  decideMeaning _ := inferInstance

end CWE.EJBDeployment.Descriptor
