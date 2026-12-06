import Vulnology.CWE.MeterTableTemporal

namespace VulnologyTests.Proofs.MeterTableTemporal

theorem case_386_different_object_within_sphere : (
open CWE CWE.MeterTable in ∀ (r : Resolutions) (p : Policy), p.fixedForObject = true → r.earlier ≠ r.later → r.later ∈ p.intended → SymbolicNameNotMappingToCorrectObject (r.model p) false ∧ ¬ IncorrectlyResolvedReference (r.model p).reference true
) :=
open CWE CWE.MeterTable in fun r p fixed different inside => ⟨(rebind_iff r p).mpr ⟨fixed, different⟩, fun h => (later_outside_iff r p).mp h inside⟩

end VulnologyTests.Proofs.MeterTableTemporal
