import Vulnology.CWE.OwnedPages

namespace VulnologyTests.Proofs.OwnedPages

theorem case_415_owned_pages_all_addresses : (
∀ {log : List CWE.ResourceTrace.Record}, CWE.OwnedPages.Admitted log → ∀ (generation : Nat) (moment : Fin log.length), ¬ CWE.DoubleFree (CWE.ResourceExamples.memory log) generation moment
) :=
@CWE.OwnedPages.no_double_free

theorem case_416_owned_pages_all_addresses : (
∀ {log : List CWE.ResourceTrace.Record}, CWE.OwnedPages.Admitted log → ∀ (generation : Nat) (moment : Fin log.length), ¬ CWE.UseAfterFree (CWE.ResourceExamples.memory log) generation moment
) :=
@CWE.OwnedPages.no_use_after_free

end VulnologyTests.Proofs.OwnedPages
