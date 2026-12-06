import Vulnology.CWE.HtmlSpellingCaption

namespace VulnologyTests.Proofs.HtmlSpellingCaption

theorem html_spelling_85_controlled : (
open CWE CWE.HTMLSpelling in ImproperDoubledCharacterScriptNeutralization (changed doubledToken).model ()
) :=
by decide

theorem html_spelling_85_another_page : (
open CWE CWE.HTMLSpelling in let a := {changed doubledToken with sitePage := "unrelated"}; ¬ ImproperDoubledCharacterScriptNeutralization a.model ()
) :=
by decide

theorem html_spelling_85_inert_site : (
open CWE CWE.HTMLSpelling in let a := {changed doubledToken with controlsThroughToken := false}; ¬ ImproperDoubledCharacterScriptNeutralization a.model ()
) :=
by decide

theorem html_spelling_85_formatting : (
open CWE CWE.HTMLSpelling in let a := {changed doubledToken with caption := {(changed doubledToken).caption with role := .formatting}}; ¬ ImproperDoubledCharacterScriptNeutralization a.model ()
) :=
by decide

theorem html_spelling_85_parent_only : (
open CWE CWE.HTMLSpelling in let a := changed ⟨[1],.ordinary⟩; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperDoubledCharacterScriptNeutralization a.model ()
) :=
by exact ⟨(by change (CWE.HTMLSpelling.changed ⟨[1],.ordinary⟩).caption.violation; decide),by decide⟩

theorem html_spelling_86_controlled : (
open CWE CWE.HTMLSpelling in ImproperWebIdentifierCharacterNeutralization (changed internalToken).model ()
) :=
by decide

theorem html_spelling_86_another_page : (
open CWE CWE.HTMLSpelling in let a := {changed internalToken with sitePage := "unrelated"}; ¬ ImproperWebIdentifierCharacterNeutralization a.model ()
) :=
by decide

theorem html_spelling_86_inert_site : (
open CWE CWE.HTMLSpelling in let a := {changed internalToken with controlsThroughToken := false}; ¬ ImproperWebIdentifierCharacterNeutralization a.model ()
) :=
by decide

theorem html_spelling_86_formatting : (
open CWE CWE.HTMLSpelling in let a := {changed internalToken with caption := {(changed internalToken).caption with role := .formatting}}; ¬ ImproperWebIdentifierCharacterNeutralization a.model ()
) :=
by decide

theorem html_spelling_86_parent_only : (
open CWE CWE.HTMLSpelling in let a := changed ⟨[1],.ordinary⟩; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperWebIdentifierCharacterNeutralization a.model ()
) :=
by exact ⟨(by change (CWE.HTMLSpelling.changed ⟨[1],.ordinary⟩).caption.violation; decide),by decide⟩

theorem html_spelling_87_controlled : (
open CWE CWE.HTMLSpelling in ImproperAlternateScriptSyntaxNeutralization (changed alternateToken).model ()
) :=
by decide

theorem html_spelling_87_another_page : (
open CWE CWE.HTMLSpelling in let a := {changed alternateToken with sitePage := "unrelated"}; ¬ ImproperAlternateScriptSyntaxNeutralization a.model ()
) :=
by decide

theorem html_spelling_87_inert_site : (
open CWE CWE.HTMLSpelling in let a := {changed alternateToken with controlsThroughToken := false}; ¬ ImproperAlternateScriptSyntaxNeutralization a.model ()
) :=
by decide

theorem html_spelling_87_formatting : (
open CWE CWE.HTMLSpelling in let a := {changed alternateToken with caption := {(changed alternateToken).caption with role := .formatting}}; ¬ ImproperAlternateScriptSyntaxNeutralization a.model ()
) :=
by decide

theorem html_spelling_87_parent_only : (
open CWE CWE.HTMLSpelling in let a := changed ⟨[1],.ordinary⟩; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperAlternateScriptSyntaxNeutralization a.model ()
) :=
by exact ⟨(by change (CWE.HTMLSpelling.changed ⟨[1],.ordinary⟩).caption.violation; decide),by decide⟩

theorem html_spelling_different_units : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[1,2,3,4],.pair [1] 2 [4]⟩; ¬ ImproperDoubledCharacterScriptNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_leading : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[2,3],.internal .tag [] [2] [3] true⟩; ¬ ImproperWebIdentifierCharacterNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_trailing : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[1,2],.internal .tag [1] [2] [] true⟩; ¬ ImproperWebIdentifierCharacterNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_valid_unit : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[1,2,3],.internal .tag [1] [2] [3] false⟩; ¬ ImproperWebIdentifierCharacterNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_uri_identifier : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[1,2,3],.internal .scheme [1] [2] [3] true⟩; ImproperWebIdentifierCharacterNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_unknown_reading : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[7],.alternative [1] none none⟩; ¬ ImproperAlternateScriptSyntaxNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_different_reading : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[7],.alternative [1] (some 1) (some 2)⟩; ¬ ImproperAlternateScriptSyntaxNeutralization (changed t).model ()
) :=
by decide

theorem html_spelling_same_spelling : (
open CWE CWE.HTMLSpelling in let t : Token := ⟨[1],.alternative [1] (some 1) (some 1)⟩; ¬ ImproperAlternateScriptSyntaxNeutralization (changed t).model ()
) :=
by decide

end VulnologyTests.Proofs.HtmlSpellingCaption
