import Vulnology.CWE.CodeDownload

namespace VulnologyTests.Proofs.CodeDownload

theorem case_494_verified_before_use : (
open CWE in ∀ {L A : Type} {d : CodeDownload L A} {l a}, d.originVerified l a → d.integrityVerified l a → ¬ DownloadOfCodeWithoutIntegrityCheck d l a
) :=
fun origin bytes => CWE.CodeDownload.checked_before_use origin bytes

theorem case_494_fetched_only : (
open CWE in ∀ {L A : Type} {d : CodeDownload L A} {l a}, ¬ d.executesResponse l a → ¬ DownloadOfCodeWithoutIntegrityCheck d l a
) :=
fun stopped => CWE.CodeDownload.not_executed (d := _) stopped

end VulnologyTests.Proofs.CodeDownload
