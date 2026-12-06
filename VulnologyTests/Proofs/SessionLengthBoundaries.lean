import Vulnology.CWE.SessionLengthBoundaries

namespace VulnologyTests.Proofs.SessionLengthBoundaries

theorem case_6_without_334 : (
open CWE CWE.SessionLength in oneByte.finding ∧ ¬ SmallSpaceOfRandomValues oneByte.config.schemes () (flagSpace 2)
) :=
CWE.SessionLength.differing_requirements

theorem case_6_below_both : (
open CWE CWE.SessionLength in oneByte.finding ∧ SmallSpaceOfRandomValues oneByte.config.schemes () (flagSpace 257)
) :=
CWE.SessionLength.below_both

theorem case_6_unknown_length : (
open CWE in ∀ {App Gen U : Type} (c : SessionLengthConfig App Gen U) (a : App), (∀ g u, c.measured a g u = none) → ¬ J2EEInsufficientSessionIDLength c a
) :=
CWE.SessionLength.unavailable_length

end VulnologyTests.Proofs.SessionLengthBoundaries
