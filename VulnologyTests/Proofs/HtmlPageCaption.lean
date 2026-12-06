import Vulnology.CWE.HtmlPageCaption

namespace VulnologyTests.Proofs.HtmlPageCaption

theorem html_page_overlap : (
open CWE CWE.HTMLPage in ImproperScriptRelatedHTMLTagNeutralization changed.model () ∧ ImproperErrorPageScriptNeutralization changed.model ()
) :=
by decide

theorem html_page_80_other_page : (
open CWE CWE.HTMLPage in let a := {changed with tagPage := some "another"}; ImproperErrorPageScriptNeutralization a.model () ∧ ¬ ImproperScriptRelatedHTMLTagNeutralization a.model ()
) :=
by decide

theorem html_page_80_only_parent : (
open CWE CWE.HTMLPage in let a := {changed with tagPage := none}; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperScriptRelatedHTMLTagNeutralization a.model ()
) :=
by decide

theorem html_page_81_other_page : (
open CWE CWE.HTMLPage in let a := {changed with errorPage := some "another"}; ImproperScriptRelatedHTMLTagNeutralization a.model () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

theorem html_page_81_only_parent : (
open CWE CWE.HTMLPage in let a := {changed with errorPage := none}; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

theorem html_page_preserved : (
open CWE CWE.HTMLPage in let a := {changed with caption := {changed.caption with role := .text}}; ¬ ImproperScriptRelatedHTMLTagNeutralization a.model () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

theorem html_page_formatting : (
open CWE CWE.HTMLPage in let a := {changed with caption := {changed.caption with role := .formatting}}; ¬ ImproperScriptRelatedHTMLTagNeutralization a.model () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

theorem html_page_same_reader : (
open CWE CWE.HTMLPage in let a := {changed with caption := {changed.caption with reader := "writer"}}; ¬ ImproperScriptRelatedHTMLTagNeutralization a.model () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

theorem html_page_different_delivery : (
open CWE CWE.HTMLPage in let a := {changed with caption := {changed.caption with delivered := "another"}}; ¬ ImproperScriptRelatedHTMLTagNeutralization a.model () ∧ ¬ ImproperErrorPageScriptNeutralization a.model ()
) :=
by decide

end VulnologyTests.Proofs.HtmlPageCaption
