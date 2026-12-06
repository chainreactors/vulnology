import Vulnology.CWE.ResourceReleaseRules
import Vulnology.Mod.PointerHistory

namespace VulnologyTests.Proofs.ResourceReleaseRules__PointerHistory

theorem case_415_to_825_actual_dereference_of_the_retired_allocation : (
open CWE in ∀ {A T D P : Type} (m : MemoryManagement A T D) (p : PointerValidity A T P)
    (address : P → D) a current,
  m.release.history = p.history →
  (∀ time addr, m.freeCall a time addr → m.release.history.before time current → m.release.history.released a time) →
  (∀ earlier base addr, m.allocates a earlier base → m.freeCall a current addr →
    ∃ ptr, p.target ptr = a ∧ address ptr = addr ∧ p.valid ptr earlier ∧ p.dereferences ptr current) →
  (∀ ptr freed, p.history.released (p.target ptr) freed → p.history.before freed current → ¬ p.valid ptr current) →
  DoubleFree m a current → ∃ ptr, p.target ptr = a ∧ m.freeCall a current (address ptr) ∧ ExpiredPointerDereference p ptr current
) :=
by
  intro A T D P m p address a current same completed bind retired
  rintro ⟨scope, earlier, freed, base, addr, alloc, first, release, second, op⟩
  obtain ⟨ptr, target, atAddress, valid, dereferenced⟩ := bind earlier base addr alloc op
  have released : m.release.history.released a freed := completed freed addr release second
  refine ⟨ptr, target, atAddress ▸ op, p.expired_after_release ?_ dereferenced valid (same ▸ first) ?_ (same ▸ second) (retired ptr freed)⟩
  · rw [target, ← same]
    exact scope
  · rw [target, ← same]
    exact released

end VulnologyTests.Proofs.ResourceReleaseRules__PointerHistory
