import Vulnology.CWE.RegexAnchors

namespace VulnologyTests.Proofs.RegexAnchors

theorem case_777_to_625 : (
open CWE CWE.RegexAnchors in ∀ {O P I : Type} {m : Application O P I} {o}, RegularExpressionWithoutAnchors m o → PermissiveRegularExpression m.restriction o
) :=
CWE.RegexAnchors.to_625

theorem case_777_both_covered : (
open CWE CWE.RegexAnchors in ∀ {O P I : Type} {m : Application O P I} {o}, (∀ s, m.required o s → m.enforced o s) → ¬ RegularExpressionWithoutAnchors m o
) :=
CWE.RegexAnchors.bounded

theorem case_777_unchanged_decision : (
open CWE CWE.RegexAnchors in ∀ {O P I : Type} {m : Application O P I} {o}, (∀ result, m.correctedMatch o result → m.restriction.consume o result ≠ some false) → ¬ RegularExpressionWithoutAnchors m o
) :=
CWE.RegexAnchors.still_admitted

end VulnologyTests.Proofs.RegexAnchors
