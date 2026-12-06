import Vulnology.CWE.CodeDownload
import Vulnology.CWE.SphereTransfer

namespace CWE.CodeDownload

theorem grants_control {L A G B : Type} {d : CodeDownload L A} {l a} {t : SphereTransfer G L A B} {b : B}
    (bad : DownloadOfCodeWithoutIntegrityCheck d l a) (across : t.across)
    (received : d.fetched l a → t.crossed a) (prior : ¬ t.control.provided false t.destination l a b)
    (grants : d.executesResponse l a → t.control.provided true t.destination l a b)
    (unintended : t.control.intended true t.destination l a b = some false) : IncorrectResourceTransferBetweenSpheres t :=
  ⟨across,t.destination,l,a,b,received bad.2.1,prior,grants bad.2.2.2.1,unintended⟩

end CWE.CodeDownload
