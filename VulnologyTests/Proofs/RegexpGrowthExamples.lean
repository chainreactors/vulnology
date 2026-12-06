import VulnologyExamples.RegexpGrowthExamples

namespace VulnologyTests.Proofs.RegexpGrowthExamples

theorem case_1333_linear_sample_prefix : (
open CWE in ∀ limit n : Nat, n ≤ limit → ((RegexEvaluation.afterPrefix limit).matchingWork () ()).incurred n n
) :=
CWE.RegexEvaluation.agrees_on_prefix

theorem case_1333_finite_samples_insufficient : (
open CWE in ∀ limit : Nat, InefficientRegularExpressionComplexity (RegexEvaluation.afterPrefix limit) () () .linear
) :=
CWE.RegexEvaluation.exceeds_linear

theorem case_1333_internal_work_boundary : (
open CWE in ∀ limit : Nat, InefficientRegularExpressionComplexity (RegexEvaluation.afterPrefix limit) () () .linear ∧ ¬ InefficientAlgorithmicComplexity ((RegexEvaluation.afterPrefix limit).matchingWork () ()) .linear (RegexEvaluation.selectedSize limit limit)
) :=
CWE.RegexEvaluation.private_execution

theorem case_407_exposed_cost_family : (
open CWE in ∀ limit : Nat, InefficientAlgorithmicComplexity ((RegexEvaluation.afterPrefix limit).matchingWork () ()) .linear (RegexEvaluation.selectedSize limit (limit+2))
) :=
CWE.RegexEvaluation.exposed_growth

end VulnologyTests.Proofs.RegexpGrowthExamples
