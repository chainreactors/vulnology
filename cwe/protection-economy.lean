namespace CWE

/-- A design context fixes the deployment constraints and the protection goal,
including the legitimate operations that the mechanism must preserve. -/
structure MechanismChoice (Site Design Goal : Type) where
  usedFor : Site → Design → Goal → Prop
  feasible : Site → Design → Prop
  meets : Site → Design → Goal → Prop
  simpler : Site → Design → Design → Prop

/-- CWE-637. A feasible simpler design must serve the same protection goal. -/
def UnnecessaryComplexityInProtectionMechanism (m : MechanismChoice S D G) (s : S) (actual : D) (goal : G) :=
  m.usedFor s actual goal ∧ ∃ alternative, alternative ≠ actual ∧ m.feasible s alternative ∧
    m.meets s alternative goal ∧ m.simpler s alternative actual

namespace MechanismChoice

theorem necessary {m : MechanismChoice S D G} {s actual goal}
    (minimal : ∀ d, d ≠ actual → m.feasible s d → m.meets s d goal → ¬ m.simpler s d actual) :
    ¬ UnnecessaryComplexityInProtectionMechanism m s actual goal := by
  rintro ⟨_, d, different, feasible, adequate, less⟩
  exact minimal d different feasible adequate less

end MechanismChoice
end CWE
