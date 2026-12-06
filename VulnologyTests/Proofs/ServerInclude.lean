import Vulnology.CWE.ServerInclude

namespace VulnologyTests.Proofs.ServerInclude

theorem case_97_interpreted_directive : (
open CWE CWE.ServerInclude in (⟨true,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_97_escaped_directive : (
open CWE CWE.ServerInclude in ¬ (⟨true,false,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_97_internal_input : (
open CWE CWE.ServerInclude in ¬ (⟨false,true,true,true,true⟩ : Sample).finding
) :=
by decide

theorem case_97_generated_only : (
open CWE CWE.ServerInclude in ¬ (⟨true,true,false,true,true⟩ : Sample).finding
) :=
by decide

theorem case_97_not_web_page : (
open CWE CWE.ServerInclude in ¬ (⟨true,true,true,false,true⟩ : Sample).finding
) :=
by decide

theorem case_97_unparsed_page : (
open CWE CWE.ServerInclude in SavedCodeInjection unparsed.model.code () ∧ ¬ unparsed.finding
) :=
CWE.ServerInclude.unparsed_page

theorem case_97_to_96 : (
open CWE CWE.ServerInclude in ∀ {I W M : Type} {m : Model I W M} {i : I}, ImproperServerSideIncludeNeutralization m i → SavedCodeInjection m.code i
) :=
CWE.ServerInclude.to_96

end VulnologyTests.Proofs.ServerInclude
