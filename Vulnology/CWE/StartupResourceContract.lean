import Vulnology.CWE.CWE455FailedStartup
import Vulnology.CWE.ResourceInitializationModel

namespace CWE

/-- The resource and its initialization deadline must be bound to this attempt.
Continuing the process alone says nothing about a particular resource's contract. -/
theorem unchanged_startup_breaks_resource_contract {m : StartupFailure S F A}
    {i : ResourceInitialization R T} {s e} (resource : S → F → R) (moment : S → T)
    (scope : i.history.inScope (resource s e) (moment s))
    (due : i.due (resource s e) (moment s))
    (contract : m.responded s e (.continued []) → i.violatesContract (resource s e) (moment s))
    (bad : NonExitOnFailedInitializationAt m s e) : ImproperInitialization i (resource s e) (moment s) :=
  ⟨scope, due, contract bad.2.2.2.2.2⟩

end CWE
