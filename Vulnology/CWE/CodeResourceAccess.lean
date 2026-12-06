import Vulnology.CWE.AuthorizationRules

namespace CWE

/-- Fix the requesting principal, program point and execution context.
Read and write can have different intended and effective capabilities. -/
structure CodeResourceAccess (Resource : Type) where
  read : AccessControl Resource
  write : AccessControl Resource

def CodeResourceAccess.unrestricted (a : CodeResourceAccess R) (r : R) : Prop :=
  UnauthorizedAccess a.read r ∨ UnauthorizedAccess a.write r

end CWE
