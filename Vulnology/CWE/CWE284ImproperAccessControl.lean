import Vulnology.CWE.Decision
import Vulnology.CWE.Core

/-! CWE-284, Pillar. Definition and technical nuance: catalog.json.
Separate overpermissive specification from failure to enforce a restriction.
The request/policy may describe authentication, authorization or other access
restrictions; authorization is not identified with the entire pillar. -/
namespace CWE

abbrev SpecificationFailure (c : AccessControl α) (request : α) : Prop :=
  c.inScope request ∧ ¬ c.intended request ∧ c.specified request

abbrev EnforcementFailure (c : AccessControl α) (request : α) : Prop :=
  c.inScope request ∧ ¬ c.intended request ∧
    ¬ c.specified request ∧ c.effective request

abbrev ImproperAccessControl (c : AccessControl α) (request : α) : Prop :=
  SpecificationFailure c request ∨ EnforcementFailure c request

abbrev UnauthorizedAccess (c : AccessControl α) (request : α) : Prop :=
  c.inScope request ∧ ¬ c.intended request ∧ c.effective request

/-- Bind the observation to this request, state and approved scope. -/
abbrev ExploitedAccessControl (c : AccessControl α) (observed : α → Prop)
    (request : α) : Prop :=
  observed request ∧ UnauthorizedAccess c request

theorem unauthorizedAccess_implies_improperAccessControl
    {c : AccessControl α} {request : α} (h : UnauthorizedAccess c request) :
    ImproperAccessControl c request := by
  classical
  by_cases specified : c.specified request
  · exact Or.inl ⟨h.1, h.2.1, specified⟩
  · exact Or.inr ⟨h.1, h.2.1, specified, h.2.2⟩

theorem conformingControl_has_no_improperAccess
    {c : AccessControl α}
    (specification : ∀ r, c.inScope r → c.specified r → c.intended r)
    (enforcement : ∀ r, c.inScope r → c.effective r → c.specified r)
    (request : α) : ¬ ImproperAccessControl c request := by
  intro h
  rcases h with h | h
  · exact h.2.1 (specification request h.1 h.2.2)
  · exact h.2.2.1 (enforcement request h.1 h.2.2.2)

end CWE
