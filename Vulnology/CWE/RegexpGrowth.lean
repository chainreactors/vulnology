import Vulnology.CWE.AlgorithmicGrowth

namespace CWE

/-- The selected operation fixes the engine, expression and matching mode.
Compilation and pattern selection can have their own cost contracts. -/
structure RegexEvaluation (Engine Pattern Input : Type) where
  used : Engine → Pattern → Prop
  matchingWork : Engine → Pattern → AlgorithmWork Input

def InefficientRegularExpressionComplexity (m : RegexEvaluation E P I) (engine : E) (pattern : P)
    (requirement : GrowthRequirement) : Prop :=
  m.used engine pattern ∧ (m.matchingWork engine pattern).overruns requirement (fun _ _ => True)

theorem RegexEvaluation.to_algorithm {m : RegexEvaluation E P I} {engine pattern requirement}
    (e : PerformanceExposure I)
    (aligned : ∀ i w, (m.matchingWork engine pattern).incurred i w → e.costlyBehavior i w)
    (triggered : e.trigger (m.matchingWork engine pattern))
    (bad : InefficientRegularExpressionComplexity m engine pattern requirement) :
    InefficientAlgorithmicComplexity (m.matchingWork engine pattern) requirement e :=
  ⟨AlgorithmWork.growth_mono (fun i w ran _ => aligned i w ran) bad.2, triggered⟩

theorem RegexEvaluation.affine_bound {m : RegexEvaluation E P I} {engine pattern} {a b : Nat}
    (within : ∀ i w, (m.matchingWork engine pattern).incurred i w →
      w ≤ a*(m.matchingWork engine pattern).size i+b) :
    ¬ InefficientRegularExpressionComplexity m engine pattern .linear := by
  intro bad
  exact (m.matchingWork engine pattern).bounded (p := .linear) ⟨a,b,rfl⟩
    (fun i w ran _ => within i w ran) bad.2

/-- Evaluate a fixed expression with an executable matcher that returns its
decision and the work performed in the reviewed unit. -/
def RegexEvaluation.counted (pattern : P) (size : I → Nat) (run : P → I → Bool × Nat) :
    RegexEvaluation Unit P I where
  used _ actual := actual = pattern
  matchingWork _ actual := ⟨size, fun input w => w = (run actual input).2⟩

theorem RegexEvaluation.one_transition_per_unit (pattern : P) (size : I → Nat)
    (run : P → I → Bool × Nat) (exactCost : ∀ i, (run pattern i).2 = size i) :
    let model := counted pattern size run
    ¬ InefficientRegularExpressionComplexity model () pattern .linear ∧
      ∀ e, ¬ InefficientAlgorithmicComplexity (model.matchingWork () pattern) .linear e := by
  let m := counted pattern size run
  have within : ∀ i w, (m.matchingWork () pattern).incurred i w → w ≤ 1*(m.matchingWork () pattern).size i+0 := by
    rintro i w rfl
    simpa [m,counted] using Nat.le_of_eq (exactCost i)
  exact ⟨affine_bound within, fun _ bad => AlgorithmWork.bounded (p := .linear) ⟨1,0,rfl⟩
    (fun i w ran _ => within i w ran) bad.1⟩

end CWE
