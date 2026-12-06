import Vulnology.CWE.ObjectAttributeUpdate
import Vulnology.CWE.DynamicallyManagedResource

namespace CWE

/-- Fix an update site, its input and actor. A storage location has identity
independent of the field name used to select it. -/
structure PrototypeAttributeUpdate (Object Field Location : Type) where
  update : AttributeUpdate Object Field Location
  access : CodeResourceAccess Location
  ancestor : Object → Object → Prop
  owns : Object → Location → Prop

namespace PrototypeAttributeUpdate

variable {O F L : Type}

def Target (m : PrototypeAttributeUpdate O F L) (receiver : O) (field : F) (loc : L) : Prop :=
  m.update.specifies receiver field ∧ m.update.binds receiver field loc ∧
    ∃ owner, owner ≠ receiver ∧ m.ancestor receiver owner ∧ m.owns owner loc

def _root_.CWE.ImproperlyControlledModificationOfObjectPrototypeAttributes
    (m : PrototypeAttributeUpdate O F L) (receiver : O) (loc : L) : Prop :=
  m.update.upstream ∧ (∃ field, m.Target receiver field loc) ∧ UnauthorizedAccess m.access.write loc

theorem confined {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}
    (guard : ∀ field, m.Target o field loc → m.access.write.effective loc → m.access.write.intended loc) :
    ¬ ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc := by
  rintro ⟨_, ⟨f,h⟩, _, denied, effective⟩
  exact denied (guard f h effective)

theorem detached {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}
    (noOwner : ∀ p, p ≠ o → m.ancestor o p → ¬ m.owns p loc) :
    ¬ ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc := by
  rintro ⟨_, ⟨_, _, _, p, other, parent, owns⟩, _⟩
  exact noOwner p other parent owns

/-- The parent specifically requires at least two different input-selected fields. -/
theorem to_915 {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}
    (bad : ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc)
    (batch : ∀ field, m.Target o field loc → ∃ other, m.update.specifies o other ∧ field ≠ other) :
    ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes m.access m.update o loc := by
  obtain ⟨upstream, ⟨field,target⟩, write⟩ := bad
  obtain ⟨other, specified, distinct⟩ := batch field target
  exact ⟨upstream, ⟨field,other,target.1,specified,distinct,target.2.1⟩, write⟩

theorem to_913 {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L} (managed : L → Prop)
    (bad : ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc) (dynamic : managed loc) :
    ImproperControlOfDynamicallyManagedCodeResources m.access managed loc :=
  ⟨dynamic, Or.inr bad.2.2⟩

/-- Finite countermodel with one field and two objects; no executable mutation. -/
def singleton : PrototypeAttributeUpdate Bool Unit Unit where
  update := ⟨True, fun _ _ => True, fun _ _ _ => True⟩
  access := let denied : AccessControl Unit := ⟨fun _ => True, fun _ => False, fun _ => False, fun _ => True⟩
            ⟨denied,denied⟩
  ancestor receiver owner := receiver = false ∧ owner = true
  owns owner _ := owner = true

theorem singleton_write : ImproperlyControlledModificationOfObjectPrototypeAttributes singleton false () :=
  ⟨trivial, ⟨(),trivial,trivial,true,by decide,⟨rfl,rfl⟩,rfl⟩, trivial,id,trivial⟩

theorem singleton_without_batch :
    ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes singleton.access singleton.update false () :=
  AttributeUpdate.single_field (fun _ _ _ _ => rfl)

theorem singleton_fixed_storage :
    ¬ ImproperControlOfDynamicallyManagedCodeResources singleton.access (fun _ => False) () :=
  fun bad => bad.1

end PrototypeAttributeUpdate
end CWE
