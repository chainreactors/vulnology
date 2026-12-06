import Vulnology.CWE.Decision

/-! A bound expression and input must actually be interpreted. The approved
match and allowed languages are independent of that expression. A recorded
failed compilation is `none`; absence of an attempt is not an execution.
-/
namespace CWE

structure RegularExpressionMatching (Occurrence : Type u) (Pattern : Type v) (Input : Type w) where
  inScope : Occurrence → Prop
  expression : Occurrence → Pattern
  input : Occurrence → Input
  performed : Occurrence → Pattern → Input → Option Bool → Prop
  expectedMatch : Occurrence → Input → Prop

/-- Interpret one recorded attempt using its bound pattern and input. The
independent contract can describe any intended language over these inputs. -/
def RegularExpressionMatching.observed (pattern : P) (input : I) (result : Option Bool)
    (intended : I → Prop) : RegularExpressionMatching Unit P I where
  inScope := fun _ => True
  expression := fun _ => pattern
  input := fun _ => input
  performed := fun _ p i value => p = pattern ∧ i = input ∧ value = result
  expectedMatch := fun _ => intended

abbrev RegularExpressionMatching.Performed
    (m : RegularExpressionMatching Occurrence Pattern Input)
    (occurrence : Occurrence) (result : Option Bool) : Prop :=
  m.inScope occurrence ∧ m.performed occurrence (m.expression occurrence) (m.input occurrence) result

def IncorrectRegularExpression
    (m : RegularExpressionMatching Occurrence Pattern Input) (occurrence : Occurrence) : Prop :=
  ∃ result, m.Performed occurrence result ∧
    ¬ Decision.Correct (m.expectedMatch occurrence (m.input occurrence)) result

/-- At this occurrence the bound expression completed with a non-match on an
input in its independently specified match language (CWE-186). -/
def OverlyRestrictiveRegularExpression
    (m : RegularExpressionMatching Occurrence Pattern Input) (occurrence : Occurrence) : Prop :=
  m.Performed occurrence (some false) ∧ m.expectedMatch occurrence (m.input occurrence)

theorem observed_restrictive_iff (p : P) (i : I) (result : Option Bool) (intended : I → Prop) :
    OverlyRestrictiveRegularExpression (RegularExpressionMatching.observed p i result intended) () ↔
      result = some false ∧ intended i := by
  simp [OverlyRestrictiveRegularExpression, RegularExpressionMatching.Performed,
    RegularExpressionMatching.observed, eq_comm]

theorem restrictiveRegularExpression_implies_incorrect
    {m : RegularExpressionMatching Occurrence Pattern Input} {occurrence}
    (miss : OverlyRestrictiveRegularExpression m occurrence) : IncorrectRegularExpression m occurrence :=
  ⟨some false, miss.1, fun correct => Decision.rejected_implies_not_property correct rfl miss.2⟩

/-- The three ways an actual attempt can violate its matching contract. -/
theorem incorrectRegularExpression_iff
    (m : RegularExpressionMatching Occurrence Pattern Input) (occurrence : Occurrence) :
    IncorrectRegularExpression m occurrence ↔
      m.Performed occurrence none ∨ OverlyRestrictiveRegularExpression m occurrence ∨
      (m.Performed occurrence (some true) ∧ ¬ m.expectedMatch occurrence (m.input occurrence)) := by
  classical
  constructor
  · rintro ⟨_ | matched, actual, wrong⟩
    · exact Or.inl actual
    · cases matched with
      | false => exact Or.inr (Or.inl ⟨actual, by simpa [Decision.Correct, Decision.Agrees] using wrong⟩)
      | true => exact Or.inr (Or.inr ⟨actual, by simpa [Decision.Correct, Decision.Agrees] using wrong⟩)
  · rintro (absent | miss | ⟨matched, unintended⟩)
    · exact ⟨none, absent, Decision.absent_not_correct _⟩
    · exact restrictiveRegularExpression_implies_incorrect miss
    · exact ⟨some true, matched, fun correct => unintended (Decision.accepted_implies_property correct rfl)⟩

theorem correctRegularExpressions_exclude_incorrect
    {m : RegularExpressionMatching Occurrence Pattern Input} {occurrence}
    (correct : ∀ result, m.Performed occurrence result →
      Decision.Correct (m.expectedMatch occurrence (m.input occurrence)) result) :
    ¬ IncorrectRegularExpression m occurrence := by
  rintro ⟨result,actual,wrong⟩
  exact wrong (correct result actual)

end CWE
