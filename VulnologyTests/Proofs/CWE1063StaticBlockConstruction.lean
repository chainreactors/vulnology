import Vulnology.CWE.CWE1063StaticBlockConstruction

namespace VulnologyTests.Proofs.CWE1063StaticBlockConstruction

theorem case_1063_region_complete : (
open CWE CWE.ClassConstruction in ∀ r : Region, CreationOfClassInstanceWithinStaticCodeBlock r.model () ↔ r.kind = .staticBlock ∧ r.creations ≠ []
) :=
open CWE CWE.ClassConstruction in region_iff

theorem case_1063_storage_creation : (
open CWE CWE.ClassConstruction in ∀ r : Region, r.hasDeclarationInitializer → CreationOfClassInstanceWithinStaticCodeBlock r.model ()
) :=
open CWE CWE.ClassConstruction in fun _ => of_initializer

theorem case_1063_local_initializer : (
open CWE CWE.ClassConstruction in let r : Region := ⟨.staticBlock, [⟨12, 8, .localInitializer 3⟩]⟩; r.hasDeclarationInitializer
) :=
open CWE CWE.ClassConstruction in by exact ⟨rfl, ⟨12, 8, .localInitializer 3⟩, by decide, 3, Or.inl rfl⟩

theorem case_1063_discarded_no_initializer : (
open CWE CWE.ClassConstruction in let r : Region := ⟨.staticBlock, [⟨12, 8, .discarded⟩]⟩; CreationOfClassInstanceWithinStaticCodeBlock r.model () ∧ ¬ r.hasDeclarationInitializer
) :=
open CWE CWE.ClassConstruction in by exact ⟨(region_iff _).mpr ⟨rfl, by decide⟩, by simp [Region.hasDeclarationInitializer]⟩

theorem case_1063_method : (
open CWE CWE.ClassConstruction in let r : Region := ⟨.method, [⟨12, 8, .returned⟩]⟩; ¬ CreationOfClassInstanceWithinStaticCodeBlock r.model ()
) :=
open CWE CWE.ClassConstruction in fun h => RegionKind.noConfusion h.1

end VulnologyTests.Proofs.CWE1063StaticBlockConstruction
