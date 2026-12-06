import VulnologyTests.Assert
import Vulnology.CWE.StorageMediumModel

namespace VulnologyTests.Rejections.StorageMediumModel

-- storage-medium-sealed-memory-cleartext-overclaim
expect_proof_error
example : (
open CWE in ∀ (m : StorageMedia Unit Unit Unit Unit Unit),
  m.handling.sensitive (m.handling.information ()) → m.memory () () →
  m.handling.Present () () (.stored ()) →
  ¬ m.handling.cleartext () (m.handling.information ()) →
  CleartextSensitiveMemoryStorage m ()
) :=
by
  intro m sensitive medium present sealed
  refine ⟨sensitive, (), ⟨(), present, ?_⟩, medium⟩
  exact present

-- storage-medium-sealed-gui-cleartext-overclaim
expect_proof_error
example : (
open CWE in ∀ (m : StorageMedia Unit Unit Unit Unit Unit),
  m.handling.sensitive (m.handling.information ()) → m.gui () () →
  m.handling.Present () () (.stored ()) →
  ¬ m.handling.cleartext () (m.handling.information ()) →
  CleartextSensitiveGUIStorage m ()
) :=
by
  intro m sensitive medium present sealed
  refine ⟨sensitive, (), ⟨(), present, ?_⟩, medium⟩
  exact present

end VulnologyTests.Rejections.StorageMediumModel
