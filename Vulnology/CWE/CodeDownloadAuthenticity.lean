import Vulnology.CWE.CodeDownload
import Vulnology.CWE.DataAuthenticity

namespace CWE.CodeDownload

theorem accepted_invalid {L A R : Type} {d : CodeDownload L A} {l a} {m : DataAuthenticity R} {r}
    (bad : DownloadOfCodeWithoutIntegrityCheck d l a) (applies : m.verification.Applies r)
    (check : m.verification.Correct r → d.originVerified l a ∧ d.integrityVerified l a)
    (accepted : d.executesResponse l a → m.accepts r) (invalid : ¬ m.valid r)
    (adequate : m.rejectedWithAdequateVerification r) : InsufficientVerificationOfDataAuthenticity m r :=
  ⟨applies,fun correct => bad.2.2.2.2 (check correct),accepted bad.2.2.2.1,invalid,adequate⟩

end CWE.CodeDownload
