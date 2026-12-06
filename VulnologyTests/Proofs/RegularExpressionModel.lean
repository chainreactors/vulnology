import Vulnology.CWE.RegularExpressionModel

namespace VulnologyTests.Proofs.RegularExpressionModel

theorem case_186_implies_185 : (
open CWE in ∀ {O P I : Type} {m : RegularExpressionMatching O P I} {o}, OverlyRestrictiveRegularExpression m o → IncorrectRegularExpression m o
) :=
by intro O P I m o; exact CWE.restrictiveRegularExpression_implies_incorrect

theorem case_185_match_outcomes : (
open CWE in ∀ {O P I : Type} (m : RegularExpressionMatching O P I) o, IncorrectRegularExpression m o ↔ m.Performed o none ∨ OverlyRestrictiveRegularExpression m o ∨ (m.Performed o (some true) ∧ ¬ m.expectedMatch o (m.input o))
) :=
by intro O P I; exact CWE.incorrectRegularExpression_iff

end VulnologyTests.Proofs.RegularExpressionModel
