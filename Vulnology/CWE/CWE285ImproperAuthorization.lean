import Vulnology.CWE.Decision
import Vulnology.CWE.CWE284ImproperAccessControl

/-! CWE-285, Class. Required authorization is missing or performed incorrectly.
This definition is independent of its children and of observed exploitation. -/
namespace CWE

abbrev ImproperAuthorization (a : Authorization α) (request : α) : Prop :=
  a.Applies request ∧ ¬ a.CheckCorrect request

theorem improperAuthorization_of_unentitled_without_denial {a : Authorization α} {request}
    (required : a.Applies request) (unentitled : ¬ a.access.intended request)
    (notDenied : a.check request ≠ some false) : ImproperAuthorization a request := by
  refine ⟨required, ?_⟩
  rintro ⟨decision, present, agrees⟩
  cases decision with
  | false => exact notDenied present
  | true => exact unentitled (agrees.mp rfl)

theorem correctAuthorization_excludes_improperAuthorization
    {a : Authorization α} {request : α} (correct : a.CheckCorrect request) :
    ¬ ImproperAuthorization a request :=
  fun h => h.2 correct

end CWE
