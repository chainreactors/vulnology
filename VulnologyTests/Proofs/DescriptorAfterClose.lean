import Vulnology.CWE.DescriptorAfterClose

namespace VulnologyTests.Proofs.DescriptorAfterClose

theorem case_910_parent : (
open CWE in ∀ {D T : Type} {m : FileDescriptorHistory D T} {d : D} {t : T}, UseOfFileDescriptorAfterClose m d t → OperationAfterRelease m.history d t
) :=
@CWE.FileDescriptorHistory.afterRelease

end VulnologyTests.Proofs.DescriptorAfterClose
