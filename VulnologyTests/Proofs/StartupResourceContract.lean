import Vulnology.CWE.StartupResourceContract

namespace VulnologyTests.Proofs.StartupResourceContract

theorem case_455_resource_contract : (
open CWE in ∀ {S F A R T : Type} {m : StartupFailure S F A} {i : ResourceInitialization R T} {s e} (resource : S → F → R) (moment : S → T), i.history.inScope (resource s e) (moment s) → i.due (resource s e) (moment s) → (m.responded s e (.continued []) → i.violatesContract (resource s e) (moment s)) → NonExitOnFailedInitializationAt m s e → ImproperInitialization i (resource s e) (moment s)
) :=
@CWE.unchanged_startup_breaks_resource_contract

end VulnologyTests.Proofs.StartupResourceContract
