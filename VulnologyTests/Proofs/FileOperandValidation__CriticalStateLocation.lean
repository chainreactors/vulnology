import Vulnology.CWE.FileOperandValidation
import Vulnology.CWE.CriticalStateLocation

namespace VulnologyTests.Proofs.FileOperandValidation__CriticalStateLocation

theorem case_73_transient_file_selection_does_not_expose_stored_state : (
open CWE in
  let transient : StoredState Bool String Unit Unit Unit :=
    ⟨fun _ _ _ => False, fun _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => some false⟩
  ∃ files : FileOperandControl Unit Bool Bool, ExternalControlOfFileNameOrPath files ∧
    ∀ c, ¬ ExternalControlOfCriticalStateData transient c
) :=
open CWE in by
  obtain ⟨files, _, _, selected, _⟩ := FileOperandControl.ordinary_valid_paths
  exact ⟨files, selected, fun _ ⟨_, _, _, _, impossible, _⟩ => impossible⟩

end VulnologyTests.Proofs.FileOperandValidation__CriticalStateLocation
