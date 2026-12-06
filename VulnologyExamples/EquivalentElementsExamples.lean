import Vulnology.CWE.CaptionEquivalence

namespace CWE.EquivalentElements.Captions.Examples

def ordinary : Pair := ⟨⟨"**leaf**",some .strong,"marked literal",none,"**leaf**",true,some false⟩,
  ⟨"__leaf__",some .strong,"__leaf__",some .strong,"leaf",true,some false⟩⟩

theorem fails : ordinary.violation := by decide

theorem different_roles : ¬ {ordinary with second := {ordinary.second with baseline := some .emphasis}}.violation := by decide

theorem both_plain : ¬ {ordinary with second := {ordinary.second with after := none, visible := "__leaf__"}}.violation := by decide

theorem both_controls : ¬ {ordinary with first := {ordinary.first with after := some .strong, visible := "leaf"}}.violation := by decide

theorem internal_pair : ordinary.violation ∧
    ¬ (FailureToSanitizeIntoDataPlane ordinary.model.filter false ∨ FailureToSanitizeIntoDataPlane ordinary.model.filter true) := by
  refine ⟨fails, ?_⟩
  rintro (⟨_,_,_,_,⟨_,source⟩,_⟩ | ⟨_,_,_,_,⟨_,source⟩,_⟩) <;> cases source

end CWE.EquivalentElements.Captions.Examples
