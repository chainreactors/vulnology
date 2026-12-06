import Vulnology.CWE.PackageScope
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.PackageBoundary

/-- Admission observed in a state and the authorized population for a goal
belong to the execution and its resource policy. A source modifier supplies neither. -/
structure Execution (State Event Resource Package Goal Principal : Type) where
  step : State → Event → State → Prop
  inScope : State → Resource → Prop
  admitted : State → Resource → Package → Principal → Prop
  authorized : Resource → Goal → Principal → Prop

def Execution.protocol (x : Execution S E R P G A) (m : PackageBoundary R P G) : ResourceProtocol S E R where
  step := x.step
  inScope := x.inScope
  controlled state resource := ∀ pkg goal principal, m.requires resource goal → m.packageScope resource pkg →
    x.admitted state resource pkg principal → x.authorized resource goal principal

theorem reachable_loss (m : PackageBoundary R P G) (x : Execution S E R P G A)
    {initial final : S} {history : List E} {r p g a} (weak : RelianceOnPackageLevelScope m r p g)
    (run : TransitionSystem.Runs x.step initial history final) (scope : x.inScope final r)
    (admitted : x.admitted final r p a) (outside : ¬ x.authorized r g a) :
    ImproperResourceControl (x.protocol m) initial :=
  ⟨history, final, run, fun safe => outside (safe r scope p g a weak.1 weak.2.1 admitted)⟩

/-- All observed operations satisfy policy even with this unsupported design assumption. -/
theorem reliance_without_loss :
    ∃ (m : PackageBoundary Unit Unit Unit) (x : Execution Unit Unit Unit Unit Unit Unit),
      RelianceOnPackageLevelScope m () () () ∧ ¬ ImproperResourceControl (x.protocol m) () := by
  refine ⟨⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => False, fun _ _ => False⟩,
    ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ => True⟩,
    ⟨trivial, trivial, trivial, id, id⟩, ?_⟩
  rintro ⟨_, _, _, violated⟩
  exact violated (fun _ _ _ _ _ _ _ _ => trivial)

end CWE.PackageBoundary
