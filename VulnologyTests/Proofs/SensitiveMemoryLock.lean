import Vulnology.CWE.SensitiveMemoryLock

namespace VulnologyTests.Proofs.SensitiveMemoryLock

theorem case_591_uncovered : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨true,some true,[some false]⟩; SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_partial : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨true,some true,[some true,some false]⟩; SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_covered : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨true,some true,[some true,some true]⟩; ¬ SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_public : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨true,some false,[some false]⟩; ¬ SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_absent : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨false,some true,[some false]⟩; ¬ SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_unknown_classification : (
open CWE CWE.MemoryLock in let e : Assessment := ⟨true,none,[some false]⟩; ¬ SensitiveDataStorageInImproperlyLockedMemory e.model ()
) :=
by decide

theorem case_591_missing_page_evidence : (
open CWE CWE.MemoryLock in coverage [some true,none] = none ∧ coverage [] = none ∧ coverage [some false,none] = some false
) :=
by decide

theorem case_591_to_413 : (
open CWE CWE.MemoryLock in ∀ {O R I L : Type} {m : Storage O R I} {o : O} (arrangements : List L) (exclusive : R → O → Prop) (correct : R → O → L → Prop), SensitiveDataStorageInImproperlyLockedMemory m o → (∀ range value, m.content.SensitiveAt o range value → m.memory o range → exclusive range o) → (∀ range lock, lock ∈ arrangements → correct range o lock → m.protectedAt o range ≠ some false) → ∃ range, ImproperResourceLocking (LockOperation.mk range (some o)) arrangements exclusive correct
) :=
CWE.MemoryLock.to_413

theorem case_591_without_exclusive_access : (
open CWE CWE.MemoryLock in ∀ {L : Type} (arrangements : List L) (correct : Unit → Unit → L → Prop), SensitiveDataStorageInImproperlyLockedMemory unpinned.model () ∧ ¬ ImproperResourceLocking (LockOperation.mk () (some ())) arrangements (fun _ _ => False) correct
) :=
CWE.MemoryLock.no_exclusive_access

theorem case_591_without_disclosure : (
open CWE CWE.MemoryLock in ∀ {A : Type} (access : InformationExposure Unit Unit Unit A), (∀ a, ¬ access.obtainable () () a ()) → SensitiveDataStorageInImproperlyLockedMemory unpinned.model () ∧ ¬ ExposureOfSensitiveInformation access ()
) :=
CWE.MemoryLock.no_disclosure

end VulnologyTests.Proofs.SensitiveMemoryLock
