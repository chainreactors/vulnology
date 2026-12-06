import Vulnology.CWE.CompressedInput

namespace VulnologyTests.Proofs.CompressedInput

theorem case_409_conforming_outcomes : (
open CWE in ∀ {I O : Type} {m : CompressedIntake I O} {p : CompressionReview}, (∀ i s o, m.denotes i s → p.highRatio s → p.largeOutput s.decoded → m.handling i o → m.conforms i s o) → ¬ ImproperHandlingOfHighlyCompressedData m p
) :=
@CWE.CompressedIntake.controlled

end VulnologyTests.Proofs.CompressedInput
