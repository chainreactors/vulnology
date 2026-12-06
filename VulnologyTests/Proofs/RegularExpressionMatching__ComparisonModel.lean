import Vulnology.CWE.RegularExpressionMatching
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.RegularExpressionMatching__ComparisonModel

theorem case_185_to_697_completed_match_compared_to_contract : (
open CWE in ∀ {O P I : Type} (regex : RegularExpressionMatching O P I) (m : Comparison O (Sum P I) Bool) site,
  m.securityRelevant site →
  m.left site = Sum.inl (regex.expression site) → m.right site = Sum.inr (regex.input site) →
  ¬ regex.Performed site none →
  (∀ result, regex.Performed site (some result) → m.Performed site result) →
  (∀ result, m.correct site (Sum.inl (regex.expression site)) (Sum.inr (regex.input site)) result →
    Decision.Agrees (regex.expectedMatch site (regex.input site)) result) →
  IncorrectRegularExpression regex site → IncorrectComparison m site
) :=
by
  intro O P I regex m site relevant left right completed bound agrees
  rintro ⟨result, read, error⟩
  cases result with
  | none => exact (completed read).elim
  | some verdict =>
    refine ⟨relevant, verdict, bound verdict read, fun correct => error ⟨verdict, rfl, ?_⟩⟩
    rw [left, right] at correct
    exact agrees verdict correct

theorem case_185_compilation_failure_produces_no_comparison_result : (
open CWE in
  let regex := RegularExpressionMatching.observed () () none (fun _ => True)
  let compared : Comparison Unit (Sum Unit Unit) Bool :=
    ⟨fun _ => True, fun _ => True, fun _ => .inl (), fun _ => .inr (),
      fun _ => none, fun _ => True, fun _ _ _ result => result = true⟩
  IncorrectRegularExpression regex () ∧ ¬ IncorrectComparison compared ()
) :=
open CWE in by
  refine ⟨⟨none, ⟨trivial, rfl, rfl, rfl⟩, Decision.absent_not_correct _⟩, ?_⟩
  rintro ⟨_, result, ⟨_, _, impossible⟩, _⟩
  cases impossible

end VulnologyTests.Proofs.RegularExpressionMatching__ComparisonModel
