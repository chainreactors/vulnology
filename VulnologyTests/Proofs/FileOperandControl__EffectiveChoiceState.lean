import Vulnology.CWE.FileOperandControl
import Vulnology.CWE.EffectiveChoiceState

namespace VulnologyTests.Proofs.FileOperandControl__EffectiveChoiceState

theorem case_73_to_642_persisted_effective_file_operand : (
open CWE in ∀ {A C R L B : Type} (files : FileOperandControl A C R)
    (state : StoredState C String L A B) (slot : C → L) (op : B),
  (∀ c path resource, files.reference.uses c path resource → state.stored c path (slot c) ∧ state.critical c path) →
  (∀ actor x y first last, files.canSupply actor x → files.canSupply actor y →
    files.operand x = some first → files.operand y = some last → first ≠ last →
    state.accessible y (slot y) actor op) →
  (∀ actor c, files.user actor → files.canSupply actor c → state.permitted c (slot c) actor op = some false) →
  ExternalControlOfFileNameOrPath files → ∃ c, ExternalControlOfCriticalStateData state c
) :=
by
  intro A C R L B files state slot op observed accessible denied
  rintro ⟨actor, x, y, user, change⟩
  have recorded : ∀ path, files.operand y = some path → state.stored y path (slot y) ∧ state.critical y path := by
    intro path current
    obtain ⟨resource, used⟩ := (files.used y path current).2
    exact observed y path resource used
  exact ⟨y, state.from_changed_value y slot op change
    (fun v current => (recorded v current).1) (fun v current => (recorded v current).2)
    (fun first last => accessible actor x y first last change.1 change.2.1)
    (denied actor y user change.2.1)⟩

end VulnologyTests.Proofs.FileOperandControl__EffectiveChoiceState
