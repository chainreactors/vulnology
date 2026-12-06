import Vulnology.CWE.PlatformBehavior

namespace CWE

/-- The selected representation actually depends on this low-level construct.
Its permitted layouts may vary across machines even when the current product
is deployed on only one machine. -/
def RelianceOnMachineDependentDataRepresentation (used : Prop) (depends : Construct → Prop)
    (layout : Construct → PlatformBehavior P I O) : Prop :=
  used ∧ ∃ c, depends c ∧ (layout c).varies

theorem uniform_constructs_exclude_1102 {depends : C → Prop} {layout : C → PlatformBehavior P I O} (used)
    (fixed : ∀ c, depends c → ¬ (layout c).varies) :
    ¬ RelianceOnMachineDependentDataRepresentation used depends layout := by
  rintro ⟨_, c, selected, varies⟩
  exact fixed c selected varies

end CWE
