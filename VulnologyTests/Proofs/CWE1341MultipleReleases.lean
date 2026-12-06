import Vulnology.CWE.CWE1341MultipleReleases

namespace VulnologyTests.Proofs.CWE1341MultipleReleases

theorem case_1341_successful_reopen : (
∀ {R T : Type} {c : CWE.ReleaseCalls R T} {r : R} {last : T}, (∀ first, c.attempted r first → c.before first last → ∃ mid, c.before first mid ∧ c.before mid last ∧ c.opened r mid) → ¬ CWE.MultipleReleasesOfSameResourceOrHandle c r last
) :=
@CWE.interveningOpen_excludes_repeatedRelease

end VulnologyTests.Proofs.CWE1341MultipleReleases
