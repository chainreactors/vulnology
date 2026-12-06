import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.CWE269ImproperPrivilegeManagement

/-! CWE-639, Base. Modifying a user-controllable identifying key permits access
to another user's data without entitlement. Authentication and equal roles are
not universal prerequisites in the official description. -/
namespace CWE

abbrev UserControlledKeyBypass (k : KeyAccess Actor Key Resource)
    (resource : Resource) : Prop :=
  k.inScope ∧ k.original ≠ k.replacement ∧
    k.canModify k.original k.replacement ∧ k.selects k.replacement resource ∧
    (∃ owner, k.belongsTo resource owner ∧ owner ≠ k.actor) ∧
    ¬ k.entitled resource ∧ k.accessible k.replacement resource

/-- Use the actual configuration supplied by the bound access model rather
than guessing whether this key bypass is a specification or enforcement fault. -/
theorem userControlledKeyBypass_with_control_implies_improperAccessControl
    {k : KeyAccess Actor Key Resource} {resource : Resource}
    (h : UserControlledKeyBypass k resource) (c : AccessControl Resource)
    (scope : c.inScope resource)
    (policy : c.intended resource ↔ k.entitled resource)
    (effective : k.accessible k.replacement resource → c.effective resource) :
    ImproperAccessControl c resource :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨scope, fun permitted => h.2.2.2.2.2.1 (policy.mp permitted),
      effective h.2.2.2.2.2.2⟩

theorem enforcedEntitlement_excludes_userControlledKeyBypass
    {k : KeyAccess Actor Key Resource}
    (enforced : ∀ key resource, k.accessible key resource → k.entitled resource)
    (resource : Resource) : ¬ UserControlledKeyBypass k resource := by
  intro h
  exact h.2.2.2.2.2.1 (enforced k.replacement resource h.2.2.2.2.2.2)

/-- Lifting the catalog's View-1000 edge requires a performed incorrect check
bound to the same resource, scope, authorization requirement and policy. -/
theorem userControlledKeyBypass_with_check_implies_incorrectAuthorization
    {k : KeyAccess Actor Key Resource} {resource : Resource}
    (h : UserControlledKeyBypass k resource) (a : Authorization Resource)
    (inScope : a.access.inScope resource) (required : a.required resource)
    (bound : a.access.intended resource ↔ k.entitled resource)
    (allows : a.check resource = some true) :
    IncorrectAuthorization a resource := by
  refine ⟨⟨inScope, required⟩, true, allows, ?_⟩
  intro correct
  exact h.2.2.2.2.2.1 (bound.mp (correct.mp rfl))

end CWE
