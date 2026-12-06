import Vulnology.CWE.FloatingComparison
import Vulnology.CWE.ComparisonModel
import Vulnology.CWE.OperatorApplicationModel

namespace CWE.FloatingComparison

/-- A susceptible site can return the right answer on a particular call. The
comparison parent's contract must actually be violated on this occurrence. -/
theorem to_comparison {m : FloatingComparison S N O} {s : S}
    (relevant : m.comparison.securityRelevant s)
    (violates : ∀ op, m.selected s op → ∀ i a, m.sensitive s op i a →
      ¬ m.comparison.correct s (m.comparison.left s) (m.comparison.right s)
        (m.evaluate op (m.comparison.left s, m.comparison.right s)))
    (h : FloatingPointComparisonWithIncorrectOperator m s) : IncorrectComparison m.comparison s := by
  obtain ⟨_,op,sel,ran,i,a,bad⟩ := h
  exact ⟨relevant,_,ran,violates op sel i a bad⟩

theorem to_operator {m : FloatingComparison S N O} {s : S} {l : OperatorLogic S O (N × N) Bool}
    (scope : l.inScope s) (accidental : l.accidental s) (relevant : l.securityRelevant s)
    (applied : ∀ op, m.selected s op → l.applied s op (m.comparison.left s, m.comparison.right s)
      (m.evaluate op (m.comparison.left s, m.comparison.right s)))
    (alternative : ∀ op i a, m.selected s op → m.sensitive s op i a →
      ∃ intended, l.intended s (m.comparison.left s, m.comparison.right s) intended ∧
        op ≠ intended ∧ l.changesLogic s (m.comparison.left s, m.comparison.right s) op intended)
    (h : FloatingPointComparisonWithIncorrectOperator m s) : IncorrectOperator l s := by
  obtain ⟨_,op,sel,_,i,a,bad⟩ := h
  obtain ⟨intended,wanted,diff,change⟩ := alternative op i a sel bad
  exact ⟨scope,accidental,relevant,op,intended,_,_,applied op sel,wanted,diff,change⟩

end CWE.FloatingComparison
