import Vulnology.CWE.FloatingComparison

namespace VulnologyTests.Proofs.FloatingComparison

theorem case_1077_rounding_preserves_intent : (
open CWE in ∀ {S N O : Type} {m : FloatingComparison S N O} {s : S}, (∀ op i a, m.selected s op → m.represents s i a → m.approved s i (m.evaluate op i) → m.approved s i (m.evaluate op a)) → ¬ FloatingPointComparisonWithIncorrectOperator m s
) :=
@CWE.FloatingComparison.robust

theorem case_1077_observed_precision_change : (
open CWE in ∀ {N : Type} (ideal actual : N × N) (test : N × N → Bool) (expected : Bool) (relevant : Prop), FloatingPointComparisonWithIncorrectOperator (FloatingComparison.observed ideal actual test expected relevant) () ↔ test ideal = expected ∧ test actual ≠ expected
) :=
@CWE.FloatingComparison.observed_iff

end VulnologyTests.Proofs.FloatingComparison
