import Vulnology.CWE.LiteralCodeBoundary

namespace VulnologyTests.Proofs.LiteralCodeBoundary

theorem case_95_interpretation_preserved : (
open CWE CWE.LiteralDelivery in ∀ (o : Observation .expression), o.preserves → ∀ special, ¬ DynamicCodeInjection (o.codeAt .dynamic special) o.input
) :=
by intro o h special; exact (CWE.LiteralDelivery.preserved_at h .dynamic special).2.2

theorem case_96_interpretation_preserved : (
open CWE CWE.LiteralDelivery in ∀ (o : Observation .expression), o.preserves → ∀ special, ¬ SavedCodeInjection (o.codeAt .saved special) o.input
) :=
by intro o h special; exact (CWE.LiteralDelivery.preserved_at h .saved special).2.2

end VulnologyTests.Proofs.LiteralCodeBoundary
