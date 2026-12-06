import Vulnology.CWE.CWE274InsufficientPrivilegeHandling

/-! CWE-280, Base. Actual privileges are insufficient to access this resource
or functionality under its permissions, and handling violates the response
contract. Invalid subsequent state is a possible consequence, not mandatory.
The permission-to-operation projection retains scope, attempt and response. -/
namespace CWE

abbrev ImproperInsufficientPermissionHandling
    (m : PermissionOperationHandling Site Resource Action Privilege Response) (site : Site) : Prop :=
  ImproperInsufficientPrivilegeHandling m.asPrivilegeHandling site

theorem correctInsufficientPermissionResponses_exclude_defect
    {m : PermissionOperationHandling Site Resource Action Privilege Response} {site}
    (correct : ¬ m.permits site (m.target site) (m.action site) (m.operation.held site) →
      ∀ response, m.operation.responded site response → m.operation.intended site response) :
    ¬ ImproperInsufficientPermissionHandling m site :=
  correctInsufficientPrivilegeResponses_exclude_defect correct

end CWE
