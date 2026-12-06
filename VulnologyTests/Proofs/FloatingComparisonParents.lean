import Vulnology.CWE.FloatingComparisonParents

namespace VulnologyTests.Proofs.FloatingComparisonParents

theorem case_1077_to_697_incorrect_call : (
open CWE in ∀ {S N O : Type} {m : FloatingComparison S N O} {s : S}, m.comparison.securityRelevant s → (∀ op, m.selected s op → ∀ i a, m.sensitive s op i a → ¬ m.comparison.correct s (m.comparison.left s) (m.comparison.right s) (m.evaluate op (m.comparison.left s,m.comparison.right s))) → FloatingPointComparisonWithIncorrectOperator m s → IncorrectComparison m.comparison s
) :=
@CWE.FloatingComparison.to_comparison

theorem case_1077_to_480_accidental_operator : (
open CWE in ∀ {S N O : Type} {m : FloatingComparison S N O} {s : S} {l : OperatorLogic S O (N × N) Bool}, l.inScope s → l.accidental s → l.securityRelevant s → (∀ op, m.selected s op → l.applied s op (m.comparison.left s,m.comparison.right s) (m.evaluate op (m.comparison.left s,m.comparison.right s))) → (∀ op i a, m.selected s op → m.sensitive s op i a → ∃ intended, l.intended s (m.comparison.left s,m.comparison.right s) intended ∧ op ≠ intended ∧ l.changesLogic s (m.comparison.left s,m.comparison.right s) op intended) → FloatingPointComparisonWithIncorrectOperator m s → IncorrectOperator l s
) :=
@CWE.FloatingComparison.to_operator

end VulnologyTests.Proofs.FloatingComparisonParents
