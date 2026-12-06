import Vulnology.CWE.ContainerStorage

namespace VulnologyTests.Proofs.ContainerStorage

theorem case_579_unknown : (
open CWE CWE.ContainerStorage in ∀ {E C S A O : Type} {m : Model E C S A O} {e c s a o}, m.writable c o = none → ¬ NonSerializableObjectStoredInSession m e c s a o ∧ ¬ SavingUnserializableObjectsToDisk m e c o
) :=
by intro E C S A O m e c s a o unknown; exact CWE.ContainerStorage.unknown_writability unknown

theorem case_594_observed_disruption : (
open CWE CWE.ContainerStorage in ∀ {E C S A O : Type} {f : Flush E C O} {m : Model E C S A O} {e c o}, SavingUnserializableObjectsToDisk m e c o → f.memoryPressure e c → f.serializationFailed e c o → f.serviceUnavailable e c → f.disrupted m e c o
) :=
by intro E C S A O f m e c o bad load failed unavailable; exact CWE.ContainerStorage.Flush.observed_disruption bad load failed unavailable

theorem case_594_unknown : (
open CWE CWE.ContainerStorage in ∀ {E C S A O : Type} {m : Model E C S A O} {e c s a o}, m.writable c o = none → ¬ NonSerializableObjectStoredInSession m e c s a o ∧ ¬ SavingUnserializableObjectsToDisk m e c o
) :=
by intro E C S A O m e c s a o unknown; exact CWE.ContainerStorage.unknown_writability unknown

end VulnologyTests.Proofs.ContainerStorage
