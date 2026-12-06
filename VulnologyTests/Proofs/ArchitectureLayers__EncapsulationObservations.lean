import Vulnology.Mod.ArchitectureLayers
import Vulnology.CWE.EncapsulationObservations

namespace VulnologyTests.Proofs.ArchitectureLayers__EncapsulationObservations

theorem case_1054_to_1061_called_implementation : (
open CWE CWE.Encapsulation in ∀ {L C : Type} [DecidableEq L] [DecidableEq C] (arch : ArchitectureLayers.Manifest L C)
    (reveal : C × C → Option (Detail Unit C)) (policy : Detail Unit C → C → Prop),
  (∀ call ∈ arch.calls, arch.skipsLayer call.1 call.2 = some true →
    reveal call = some (.implementation call.2) ∧ policy (.implementation call.2) call.1) →
  InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer arch →
  InsufficientEncapsulation (Boundary.observed arch.calls reveal Prod.fst policy)
) :=
open CWE in fun arch reveal policy identify skipped => by
  obtain ⟨⟨caller, callee⟩, member, isSkip⟩ := List.any_eq_true.mp skipped
  have resolved : arch.skipsLayer caller callee = some true := by simpa using isSkip
  obtain ⟨actual, hidden⟩ := identify (caller, callee) member resolved
  exact ⟨_, _, hidden, (caller, callee), member, actual, rfl⟩

end VulnologyTests.Proofs.ArchitectureLayers__EncapsulationObservations
