import Vulnology.Mod.NamingConventions

namespace VulnologyTests.Proofs.NamingConventions

theorem case_1099_source_naming_rule : (
open CWE in ∀ {A S E : Type} (a : Conventions.Assessment A S E), a.kind = .sourceCode → InconsistentNamingConventions a → InappropriateSourceCodeStyle a
) :=
open CWE in fun _ source ⟨rule, approved, naming, wrong⟩ => ⟨source, rule, approved, by simpa [beq_iff_eq.mp naming, Conventions.Facet.isStyle], wrong⟩

end VulnologyTests.Proofs.NamingConventions
