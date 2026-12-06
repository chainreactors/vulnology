import VulnologyExamples.FloatingComparisonExamples

namespace VulnologyTests.Proofs.FloatingComparisonExamples

theorem case_1077_requires_floating_operands : (
open CWE in ¬ FloatingPointComparisonWithIncorrectOperator { FloatingComparisonExamples.site with bothFloating := fun _ => False } ()
) :=
CWE.FloatingComparisonExamples.nonfloating_operands

theorem case_1077_correct_current_call : (
open CWE in FloatingPointComparisonWithIncorrectOperator FloatingComparisonExamples.site () ∧ ¬ IncorrectComparison FloatingComparisonExamples.site.comparison ()
) :=
CWE.FloatingComparisonExamples.correct_call

theorem case_1077_deliberate_choice : (
open CWE in FloatingPointComparisonWithIncorrectOperator FloatingComparisonExamples.site () ∧ ¬ IncorrectOperator FloatingComparisonExamples.deliberate ()
) :=
CWE.FloatingComparisonExamples.deliberate_choice

theorem case_1077_strict_ordering : (
open CWE in FloatingPointComparisonWithIncorrectOperator (FloatingComparison.observed (1,2) (2,2) (fun p : Nat × Nat => decide (p.1 < p.2)) true False) ()
) :=
CWE.FloatingComparisonExamples.ordering_can_change

end VulnologyTests.Proofs.FloatingComparisonExamples
