import Vulnology.CWE.PromptConstruction

namespace VulnologyTests.Proofs.PromptConstruction

theorem case_1427_directive_position : (
open CWE CWE.PromptConstruction in (⟨true,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_1427_internal_input : (
open CWE CWE.PromptConstruction in ¬ (⟨false,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_1427_ordinary_text : (
open CWE CWE.PromptConstruction in ¬ (⟨true,false,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_1427_not_followed : (
open CWE CWE.PromptConstruction in ¬ (⟨true,true,false,true,true⟩ : Sample).finding
) :=
by decide

theorem case_1427_role_separated : (
open CWE CWE.PromptConstruction in CommandInjection separated.model.command () ∧ ¬ separated.finding
) :=
CWE.PromptConstruction.role_separated

theorem case_1427_other_language : (
open CWE CWE.PromptConstruction in CommandInjection shell.model.command () ∧ ¬ shell.finding
) :=
CWE.PromptConstruction.other_language

theorem case_1427_to_77 : (
open CWE CWE.PromptConstruction in ∀ {I W M : Type} {m : Model I W M} {i : I}, ImproperLLMPromptNeutralization m i → CommandInjection m.command i
) :=
CWE.PromptConstruction.to_77

end VulnologyTests.Proofs.PromptConstruction
