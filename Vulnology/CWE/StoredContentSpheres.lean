import Vulnology.CWE.InformationExposure
import Vulnology.CWE.DataProtectionModel

namespace CWE

structure StoredContentBinding {O I A Slot C R H S : Type}
    (content : InformationContent O A I) (stored : O → Slot → A → Prop)
    (clear : A → I → Prop) (scopes : StorageControlSpheres O I C R H S) (o : O) where
  resource : Slot → R
  carrier : A → C
  value : ∀ a i, content.SensitiveAt o a i → scopes.handling.information o = i
  classification : ∀ i, content.sensitive i → scopes.handling.sensitive i
  present : ∀ slot a, stored o slot a → scopes.handling.Present o (carrier a) (.stored (resource slot))
  representation : ∀ a i, clear a i → scopes.handling.cleartext (carrier a) i

theorem StoredContentBinding.outside {O I A Slot C R H S : Type}
    {content : InformationContent O A I} {stored : O → Slot → A → Prop}
    {clear : A → I → Prop} {scopes : StorageControlSpheres O I C R H S} {o : O}
    (binding : StoredContentBinding content stored clear scopes o)
    (access : ∀ slot a, stored o slot a → scopes.accessibleOutside o (binding.resource slot))
    {slot a i} (sensitive : content.SensitiveAt o a i) (actual : stored o slot a) (plain : clear a i) :
    CleartextStorageInAnotherControlSphere scopes o := by
  apply (scopes.cleartext_iff o).mpr
  refine ⟨binding.carrier a, binding.resource slot, binding.present slot a actual, ?_, ?_, access slot a actual⟩
  · rw [binding.value a i sensitive]
    exact binding.classification i sensitive.2.2.2
  · rw [binding.value a i sensitive]
    exact binding.representation a i plain

end CWE
