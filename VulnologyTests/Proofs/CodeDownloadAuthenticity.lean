import Vulnology.CWE.CodeDownloadAuthenticity

namespace VulnologyTests.Proofs.CodeDownloadAuthenticity

theorem case_494_to_345 : (
open CWE in ∀ {L A R : Type} {d : CodeDownload L A} {l a} {m : DataAuthenticity R} {r}, DownloadOfCodeWithoutIntegrityCheck d l a → m.verification.Applies r → (m.verification.Correct r → d.originVerified l a ∧ d.integrityVerified l a) → (d.executesResponse l a → m.accepts r) → ¬ m.valid r → m.rejectedWithAdequateVerification r → InsufficientVerificationOfDataAuthenticity m r
) :=
fun bad applies check accepted invalid adequate => CWE.CodeDownload.accepted_invalid bad applies check accepted invalid adequate

end VulnologyTests.Proofs.CodeDownloadAuthenticity
