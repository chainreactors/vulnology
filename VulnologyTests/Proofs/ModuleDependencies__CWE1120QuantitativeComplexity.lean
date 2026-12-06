import Vulnology.Mod.ModuleDependencies
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.ModuleDependencies__CWE1120QuantitativeComplexity

theorem case_1047_to_1120_cyclic_modules : (
open CWE in ∀ {M E : Type} (g : ModuleDependencies.Graph M) (measure : ModuleDependencies.Graph M → Except E (List M)) (roots : List M), measure g = .ok roots → (∀ m, m ∈ roots ↔ g.CircularAt m) → (ModulesWithCircularDependencies g ↔ ExcessiveCodeComplexity (fun graph => (measure graph).map List.length) (fun actual limit => limit < actual) g 0)
) :=
open CWE in fun g measure roots observed exactRoots => by
  simp [ExcessiveCodeComplexity, observed, Except.map, Except.toOption]
  constructor
  · rintro ⟨m, circ⟩
    exact List.length_pos_of_mem ((exactRoots m).mpr circ)
  · intro positive
    obtain ⟨m, member⟩ := List.exists_mem_of_ne_nil roots (List.ne_nil_of_length_pos positive)
    exact ⟨m, (exactRoots m).mp member⟩

end VulnologyTests.Proofs.ModuleDependencies__CWE1120QuantitativeComplexity
