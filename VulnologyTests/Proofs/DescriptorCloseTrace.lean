import Vulnology.CWE.DescriptorCloseTrace

namespace VulnologyTests.Proofs.DescriptorCloseTrace

theorem case_910_revocation : (
open CWE CWE.ResourceTrace in let log : List Record := [.revoke 0, .useHandle 0]; OperationAfterRelease (history log) 0 ⟨1, by decide⟩ ∧ ¬ AfterClose log 0 ⟨1, by decide⟩
) :=
CWE.ResourceTrace.revoked_without_close

theorem case_910_distinct_closes : (
open CWE.ResourceTrace in let log : List Record := [.closeHandle 0 false false, .closeHandle 1 true true, .useHandle 0]; ¬ AfterClose log 0 ⟨2, by decide⟩ ∧ ¬ AfterClose log 1 ⟨1, by decide⟩
) :=
CWE.ResourceTrace.incomplete_and_distinct_closes

end VulnologyTests.Proofs.DescriptorCloseTrace
