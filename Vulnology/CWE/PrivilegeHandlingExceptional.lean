import Vulnology.Mod.PrivilegeHandling
import Vulnology.Mod.ExceptionalHandling

/-! Optional composition with exceptional handling: permission denial is not
assumed unusual. Promotion requires an approved unusualness binding. -/
namespace CWE

abbrev PrivilegeOperationHandling.asExceptionalHandling
    (m : PrivilegeOperationHandling Site Privilege Response) (unusual : Site → Prop) :
    ExceptionalConditionHandling Site Unit Response where
  inScope := m.inScope
  reached := m.reached
  unusual := fun site _ => unusual site
  holds := fun site _ => m.attempted site ∧ ¬ m.sufficient site (m.held site)
  responded := fun site _ response => m.responded site response
  intended := fun site _ response => m.intended site response

theorem insufficientPrivilegeHandling_with_unusual_implies_exceptionalFailure
    {m : PrivilegeOperationHandling Site Privilege Response} {site} {unusual : Site → Prop}
    (h : ImproperInsufficientPrivilegeHandling m site) (approved : unusual site) :
    ImproperExceptionalConditionHandling (m.asExceptionalHandling unusual) site := by
  rcases h with ⟨scope, reached, attempted, insufficient, response, actual, wrong⟩
  exact ⟨scope, reached, (), response, approved, ⟨attempted, insufficient⟩, actual, wrong⟩

end CWE
