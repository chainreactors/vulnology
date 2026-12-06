import Vulnology.CWE.CodeDownloadTransfer

namespace VulnologyTests.Proofs.CodeDownloadTransfer

theorem case_494_to_669 : (
open CWE in ∀ {L A G B : Type} {d : CodeDownload L A} {l a} {t : SphereTransfer G L A B} {b : B}, DownloadOfCodeWithoutIntegrityCheck d l a → t.across → (d.fetched l a → t.crossed a) → ¬ t.control.provided false t.destination l a b → (d.executesResponse l a → t.control.provided true t.destination l a b) → t.control.intended true t.destination l a b = some false → IncorrectResourceTransferBetweenSpheres t
) :=
fun bad across received prior grants unintended => CWE.CodeDownload.grants_control bad across received prior grants unintended

end VulnologyTests.Proofs.CodeDownloadTransfer
