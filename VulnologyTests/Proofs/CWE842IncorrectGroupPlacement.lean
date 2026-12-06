import Vulnology.CWE.CWE842IncorrectGroupPlacement

namespace VulnologyTests.Proofs.CWE842IncorrectGroupPlacement

theorem case_842_product_duty_iff : (
open CWE in ∀ {E U G : Type} (m : GroupPlacement E U G) (responsible : E → U → GroupPlacer → Prop) (e : E) (u : U), IncorrectUserManagement (m.productDuties responsible) e u ↔ ∃ placer group, responsible e u placer ∧ PlacementOfUserIntoIncorrectGroup m e u placer group
) :=
@CWE.group_management_iff

theorem case_842_no_product_duty : (
open CWE in ∀ {E U G : Type} (m : GroupPlacement E U G) (responsible : E → U → GroupPlacer → Prop) (e : E) (u : U), (∀ who, ¬ responsible e u who) → ¬ IncorrectUserManagement (m.productDuties responsible) e u
) :=
@CWE.no_product_group_duty

end VulnologyTests.Proofs.CWE842IncorrectGroupPlacement
