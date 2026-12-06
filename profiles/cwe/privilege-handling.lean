/-! Actual operation and response under independently specified authority.
Possessing insufficient authority and mishandling that condition are separate.
`responded ... none` is a known absence; no witness is missing evidence. -/
namespace CWE

structure PrivilegeOperationHandling (Site : Type u) (Privilege : Type v) (Response : Type w) where
  inScope : Site → Prop
  reached : Site → Prop
  attempted : Site → Prop
  held : Site → Privilege → Prop
  sufficient : Site → (Privilege → Prop) → Prop
  responded : Site → Option Response → Prop
  intended : Site → Option Response → Prop

structure PermissionOperationHandling (Site : Type u) (Resource : Type v) (Action : Type w)
    (Privilege : Type x) (Response : Type y) where
  operation : PrivilegeOperationHandling Site Privilege Response
  target : Site → Resource
  action : Site → Action
  permits : Site → Resource → Action → (Privilege → Prop) → Prop

/-- Resource permissions determine sufficiency for this exact operation and
actual held privileges, rather than consulting a return-code label. -/
abbrev PermissionOperationHandling.asPrivilegeHandling
    (m : PermissionOperationHandling Site Resource Action Privilege Response) :
    PrivilegeOperationHandling Site Privilege Response :=
  { m.operation with sufficient := fun site held => m.permits site (m.target site) (m.action site) held }

end CWE
