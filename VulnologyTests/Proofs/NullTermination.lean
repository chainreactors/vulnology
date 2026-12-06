import Vulnology.CWE.NullTermination

namespace VulnologyTests.Proofs.NullTermination

theorem case_170_proper_ends : (
open CWE in ∀ {E S P : Type} {m : SequenceTermination E S P} {e : E}, (∀ s, m.produced e s → ∃ p, m.effectiveEnd s p ∧ m.allowedEnd e p) → ¬ ImproperNullTermination m e
) :=
CWE.proper_ends_exclude_improper_termination

end VulnologyTests.Proofs.NullTermination
