import Vulnology.CWE.PlatformBehavior
import Vulnology.CWE.EntityRelianceCore

namespace CWE.PlatformBehavior

/-- One actual use of the selected feature. The host supplies the assumption
made by this use and the documented guarantee for the same configurations. -/
def reliance (used assumes guaranteed : Prop) : EntityReliance Unit Unit Unit Unit Unit Unit where
  inScope _ := True
  uses _ _ _ _ _ := used
  relies _ _ _ _ _ _ := assumes
  guaranteed _ _ _ _ := guaranteed

theorem varying_use {model : PlatformBehavior P I O} {used assumes guaranteed : Prop}
    (ran : used) (requiresUniform : assumes) (sound : guaranteed → ¬ model.varies) (v : model.varies) :
    RelianceOnUnguaranteedBehavior (reliance used assumes guaranteed) () :=
  ⟨trivial, (), (), (), (), (), ran, requiresUniform, fun guarantee => sound guarantee v⟩

theorem adapts_without_invariance (used guaranteed : Prop) :
    ¬ RelianceOnUnguaranteedBehavior (reliance used False guaranteed) () := by
  rintro ⟨_, _, _, _, _, _, _, assumed, _⟩
  exact assumed

end CWE.PlatformBehavior
