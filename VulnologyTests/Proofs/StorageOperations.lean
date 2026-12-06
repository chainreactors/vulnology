import Vulnology.CWE.StorageOperations

namespace VulnologyTests.Proofs.StorageOperations

theorem case_1066_any_associated_serializer : (
open CWE in ∀ {E O I : Type} {m : AssociatedOperations E O I} {e o impl}, m.selected e o → m.provides e o impl → ∀ contains serializable, ¬ MissingSerializationMethod m contains serializable e
) :=
@CWE.associated_serializer_excludes_1066

theorem case_1097_all_required_controls : (
open CWE in ∀ {E O I : Type} {m : AssociatedOperations E O I} {e}, (∀ o, m.selected e o → m.available e o) → ∀ used storable, ¬ MissingStorableComparison m used storable e
) :=
@CWE.complete_controls_exclude_1097

end VulnologyTests.Proofs.StorageOperations
