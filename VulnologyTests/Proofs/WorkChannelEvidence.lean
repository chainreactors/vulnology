import Vulnology.CWE.WorkChannelEvidence

namespace VulnologyTests.Proofs.WorkChannelEvidence

theorem case_419_reflected_obligations : (
open CWE.WorkChannel in ∀ (e : Main), e.test = true ↔ e.meaning
) :=
CWE.WorkChannel.Main.correct

theorem case_420_reflected_level : (
open CWE.WorkChannel in ∀ (e : Pair), e.test = true ↔ e.meaning
) :=
CWE.WorkChannel.Pair.correct

end VulnologyTests.Proofs.WorkChannelEvidence
