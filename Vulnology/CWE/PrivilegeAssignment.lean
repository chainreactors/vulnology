import Vulnology.CWE.AccessControl

/-! A real assignment occurrence specializes the existing privilege operation.
Actor may carry occurrence identity/context; no scalar role hierarchy is used. -/
namespace CWE

structure PrivilegeAssignment (Actor : Type u) (Privilege : Type v) (Capability : Type w) where
  management : PrivilegeManagement Actor Privilege Capability
  occurred : Actor → Prop

end CWE
