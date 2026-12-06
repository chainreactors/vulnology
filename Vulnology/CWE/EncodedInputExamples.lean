import Vulnology.CWE.EncodedInputCoding

namespace CWE.EncodedInput.Examples

def refused : Observation := ⟨⟨[.latin1,.utf8],"palette",none⟩,some .latin1,some [.latin1,.utf8],.deliver,[]⟩
def allowed := {refused with requirement := .reject}
def unsupported := {refused with valid := some [.latin1]}
def single := {refused with schemes := [.latin1,.latin1]}
def changed := {refused with actual := some "different"}
def variant := {refused with actual := some "approved spelling", equivalent := ["approved spelling"]}

theorem rejected : (∀ k, refused.meaning k) ∧ ¬ ImproperEncodingOrDecoding refused.coding () := by
  exact ⟨fun k => by cases k <;> decide,rejected_without_172 rfl⟩

theorem out_of_sphere : ¬ unsupported.meaning .alternate ∧ unsupported.meaning .mixed ∧ unsupported.meaning .unicode := by decide

theorem single_scheme : ¬ single.meaning .mixed ∧ ¬ single.meaning .unicode ∧ ¬ single.meaning .alternate := by decide

theorem expected_rejection : ∀ k, ¬ allowed.meaning k := by intro k; cases k <;> decide

theorem normalization : ∀ k, ¬ variant.meaning k := by intro k; cases k <;> decide

theorem completed : (∀ k, changed.meaning k) ∧ ImproperEncodingOrDecoding changed.coding () := by
  have all : ∀ k, changed.meaning k := by intro k; cases k <;> decide
  exact ⟨all,to_172 (all .unicode) rfl rfl⟩

end CWE.EncodedInput.Examples
