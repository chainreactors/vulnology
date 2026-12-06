import Vulnology.Theories.Material
import Vulnology.CWE.CWE286IncorrectUserManagement

namespace CWE

inductive GroupPlacer where | product | administrator
  deriving DecidableEq, Lean.FromJson

/-- A placement occurrence fixes the environment and user. The specification
states the permitted groups. A performed outcome is an actual placement by
the indicated party, including an administrator acting independently. -/
abbrev GroupPlacement (E U G : Type) := SpecifiedBehavior.Model (E × U) GroupPlacer Unit G

def PlacementOfUserIntoIncorrectGroup (m : GroupPlacement E U G) (e : E) (u : U)
    (placer : GroupPlacer) (group : G) : Prop :=
  m.inScope (e, u) ∧ m.specified (e, u) placer () ∧ m.performs (e, u) placer () group ∧
    ¬ m.conforms (e, u) placer () group

/-- Which administrative placements the product must enforce belongs to the
deployment. The same actual placement and permitted groups are used on both sides. -/
def GroupPlacement.productDuties (m : GroupPlacement E U G) (responsible : E → U → GroupPlacer → Prop) :
    GroupPlacement E U G :=
  { m with specified := fun (e, u) placer x => responsible e u placer ∧ m.specified (e, u) placer x }

theorem group_management_iff (m : GroupPlacement E U G) (responsible : E → U → GroupPlacer → Prop)
    (e : E) (u : U) :
    IncorrectUserManagement (m.productDuties responsible) e u ↔
      ∃ placer group, responsible e u placer ∧ PlacementOfUserIntoIncorrectGroup m e u placer group := by
  constructor
  · rintro ⟨scope, placer, ⟨⟩, group, ⟨duty, known⟩, placed, forbidden⟩
    exact ⟨placer, group, duty, scope, known, placed, forbidden⟩
  · rintro ⟨placer, group, duty, scope, known, placed, forbidden⟩
    exact ⟨scope, placer, (), group, ⟨duty, known⟩, placed, forbidden⟩

theorem no_product_group_duty (m : GroupPlacement E U G) (responsible : E → U → GroupPlacer → Prop)
    (e : E) (u : U) (outside : ∀ who, ¬ responsible e u who) :
    ¬ IncorrectUserManagement (m.productDuties responsible) e u := by
  intro wrong
  obtain ⟨who, _, duty, _⟩ := (group_management_iff ..).mp wrong
  exact outside who duty

end CWE
