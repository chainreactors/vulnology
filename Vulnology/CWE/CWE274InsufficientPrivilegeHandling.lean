import Vulnology.CWE.PrivilegeHandling

/-! CWE-274, Base. Insufficient privileges for an actual operation receive an
absent/incorrect response. Ordinary, correctly handled denial is not a defect.
The catalogue discourages this entry because it overlaps CWE-280. -/
namespace CWE

abbrev ImproperInsufficientPrivilegeHandling
    (m : PrivilegeOperationHandling Site Privilege Response) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ m.attempted site ∧ ¬ m.sufficient site (m.held site) ∧
    ∃ response, m.responded site response ∧ ¬ m.intended site response

theorem correctInsufficientPrivilegeResponses_exclude_defect
    {m : PrivilegeOperationHandling Site Privilege Response} {site}
    (correct : ¬ m.sufficient site (m.held site) →
      ∀ response, m.responded site response → m.intended site response) :
    ¬ ImproperInsufficientPrivilegeHandling m site := by
  rintro ⟨_, _, _, insufficient, response, actual, wrong⟩
  exact wrong (correct insufficient response actual)

end CWE
