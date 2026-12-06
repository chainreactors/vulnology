import Vulnology.CWE.PrototypeAttributeUpdate

namespace VulnologyTests.Proofs.PrototypeAttributeUpdate

theorem case_1321_singleton : (
open CWE CWE.PrototypeAttributeUpdate in ImproperlyControlledModificationOfObjectPrototypeAttributes singleton false ()
) :=
CWE.PrototypeAttributeUpdate.singleton_write

theorem case_1321_single_not_batch : (
open CWE CWE.PrototypeAttributeUpdate in ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes singleton.access singleton.update false ()
) :=
CWE.PrototypeAttributeUpdate.singleton_without_batch

theorem case_1321_fixed_storage : (
open CWE CWE.PrototypeAttributeUpdate in ¬ ImproperControlOfDynamicallyManagedCodeResources singleton.access (fun _ => False) ()
) :=
CWE.PrototypeAttributeUpdate.singleton_fixed_storage

theorem case_1321_other_owner : (
open CWE CWE.PrototypeAttributeUpdate in ∀ {O F L : Type} {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}, (∀ p, p ≠ o → m.ancestor o p → ¬ m.owns p loc) → ¬ ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc
) :=
CWE.PrototypeAttributeUpdate.detached

theorem case_1321_permitted : (
open CWE CWE.PrototypeAttributeUpdate in ∀ {O F L : Type} {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}, (∀ field, m.Target o field loc → m.access.write.effective loc → m.access.write.intended loc) → ¬ ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc
) :=
CWE.PrototypeAttributeUpdate.confined

theorem case_1321_to_915 : (
open CWE CWE.PrototypeAttributeUpdate in ∀ {O F L : Type} {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}, ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc → (∀ field, m.Target o field loc → ∃ other, m.update.specifies o other ∧ field ≠ other) → ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes m.access m.update o loc
) :=
CWE.PrototypeAttributeUpdate.to_915

theorem case_1321_to_913 : (
open CWE CWE.PrototypeAttributeUpdate in ∀ {O F L : Type} {m : PrototypeAttributeUpdate O F L} {o : O} {loc : L}, ∀ (managed : L → Prop), ImproperlyControlledModificationOfObjectPrototypeAttributes m o loc → managed loc → ImproperControlOfDynamicallyManagedCodeResources m.access managed loc
) :=
CWE.PrototypeAttributeUpdate.to_913

end VulnologyTests.Proofs.PrototypeAttributeUpdate
