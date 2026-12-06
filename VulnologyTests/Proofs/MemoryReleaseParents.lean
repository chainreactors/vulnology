import Vulnology.CWE.MemoryReleaseParents

namespace VulnologyTests.Proofs.MemoryReleaseParents

theorem case_401_missing_release_implies_772 : (
open CWE in ∀ {A T Addr : Type} {m : MemoryManagement A T Addr} {a : A} {t : T}, MissingMemoryRelease m a t → MissingResourceRelease m.release a t
) :=
@CWE.missingMemoryRelease_implies_772

theorem case_401_missing_release_implies_404 : (
open CWE in ∀ {A T Addr : Type} {m : MemoryManagement A T Addr} {a : A} {t : T}, MissingMemoryRelease m a t → ImproperResourceRelease m.release a t
) :=
@CWE.missingMemoryRelease_implies_404

theorem case_401_reuse_excludes_leak : (
open CWE in ∀ {A T Addr : Type} {m : MemoryManagement A T Addr} {a : A} {t : T}, m.availableForReuse a t → ¬ MissingMemoryRelease m a t
) :=
@CWE.reusable_excludes_missingMemoryRelease

theorem case_401_handle_only_boundary : (
open CWE in ∃ (m : MemoryManagement Nat (Fin 3) Nat) (a : Nat) (t : Fin 3), MissingResourceRelease m.release a t ∧ ImproperResourceRelease m.release a t ∧ ¬ MissingMemoryRelease m a t
) :=
CWE.missing_handle_without_memory

end VulnologyTests.Proofs.MemoryReleaseParents
