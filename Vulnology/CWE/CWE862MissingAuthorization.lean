import Vulnology.CWE.Decision
import Vulnology.CWE.CWE285ImproperAuthorization

/-! CWE-862, Class. A required authorization check is absent.
Successful exploitation is not a prerequisite for the mechanism defect. -/
namespace CWE

abbrev MissingAuthorization (a : Authorization α) (request : α) : Prop :=
  a.Applies request ∧ a.check request = none

theorem missingAuthorization_implies_improperAuthorization
    {a : Authorization α} {request : α} (h : MissingAuthorization a request) :
    ImproperAuthorization a request := by
  refine ⟨h.1, ?_⟩
  rintro ⟨decision, present, _⟩
  rw [h.2] at present
  cases present

/-- An unauthorized capability needs a fail-open premise in addition to the
missing check. Taxonomy metadata alone does not supply that premise. -/
theorem missingAuthorization_failOpen_implies_improperAccessControl
    {a : Authorization α} {request : α} (h : MissingAuthorization a request)
    (unauthorized : ¬ a.access.intended request)
    (failOpen : a.check request = none → a.access.effective request) :
    ImproperAccessControl a.access request :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨h.1.1, unauthorized, failOpen h.2⟩

end CWE
