import Vulnology.CWE.ResourceReleaseRules
import Vulnology.CWE.ResourcePhaseInvalidation

namespace VulnologyTests.Proofs.ResourceReleaseRules__ResourcePhaseInvalidation

theorem case_415_to_666_release_operation_after_a_completed_free : (
open CWE in ∀ {A T D : Type} (m : MemoryManagement A T D) a current,
  (∀ first addr, m.freeCall a first addr → m.release.history.before first current → m.release.history.released a first) →
  (∀ addr, m.freeCall a current addr → m.release.history.operates a current) →
  DoubleFree m a current → OperationInWrongPhase m.release.history.operationPhase a current
) :=
by
  intro A T D m a current completed performs
  rintro ⟨scope, _, first, _, addr, _, _, free, before, second⟩
  exact (CWE.operationAfterRelease_iff_wrongInvalidationPhase ..).mp
    ⟨scope, performs addr second, first, before, Or.inl (completed first addr free before)⟩

end VulnologyTests.Proofs.ResourceReleaseRules__ResourcePhaseInvalidation
