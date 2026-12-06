import Vulnology.CWE.RegexpGrowth

namespace VulnologyTests.Proofs.RegexpGrowth

theorem case_1333_to_407_reachable_harm : (
open CWE in ∀ {E P I : Type} {m : RegexEvaluation E P I} {engine pattern requirement} (e : PerformanceExposure I), (∀ i w, (m.matchingWork engine pattern).incurred i w → e.costlyBehavior i w) → e.trigger (m.matchingWork engine pattern) → InefficientRegularExpressionComplexity m engine pattern requirement → InefficientAlgorithmicComplexity (m.matchingWork engine pattern) requirement e
) :=
@CWE.RegexEvaluation.to_algorithm

theorem case_1333_affine_for_fixed_pattern : (
open CWE in ∀ {E P I : Type} {m : RegexEvaluation E P I} {engine pattern} {a b : Nat}, (∀ i w, (m.matchingWork engine pattern).incurred i w → w ≤ a*(m.matchingWork engine pattern).size i+b) → ¬ InefficientRegularExpressionComplexity m engine pattern .linear
) :=
@CWE.RegexEvaluation.affine_bound

end VulnologyTests.Proofs.RegexpGrowth
