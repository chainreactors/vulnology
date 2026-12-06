import Vulnology.CWE.HeaderScripting

namespace VulnologyTests.Proofs.HeaderScripting

theorem case_644_script_header : (
open CWE CWE.HeaderScripting in Violation (⟨true,true,true,true⟩ : Sample).model ()
) :=
by decide

theorem case_644_no_raw_reader : (
open CWE CWE.HeaderScripting in ¬ Violation (⟨true,true,true,false⟩ : Sample).model ()
) :=
by decide

theorem case_644_encoded_value : (
open CWE CWE.HeaderScripting in ¬ Violation (⟨true,true,false,true⟩ : Sample).model ()
) :=
by decide

theorem case_644_internal_value : (
open CWE CWE.HeaderScripting in ¬ Violation (⟨false,true,true,true⟩ : Sample).model ()
) :=
by decide

theorem case_644_body_only : (
open CWE CWE.HeaderScripting in ImproperOutputEncoding body.encoding () ∧ ¬ Violation body ()
) :=
CWE.HeaderScripting.body_only

theorem case_644_to_116 : (
open CWE CWE.HeaderScripting in ∀ {I W M : Type} {m : Model I W M} {i : I}, Violation m i → ImproperOutputEncoding m.encoding i
) :=
CWE.HeaderScripting.to_116

theorem case_644_script_header_definition : (
open CWE CWE.HeaderScripting in ImproperHTTPHeaderScriptingNeutralization (⟨true,true,true,true⟩ : Sample).model ()
) :=
by decide

end VulnologyTests.Proofs.HeaderScripting
