import Vulnology.CWE.HtmlAttributeCaption

namespace VulnologyTests.Proofs.HtmlAttributeCaption

theorem html_attribute_same_site : (
open CWE CWE.HTMLAttribute in ImproperImageAttributeScriptNeutralization changed.model () ∧ ImproperAttributeScriptNeutralization changed.model () ∧ ImproperEncodedURISchemeNeutralization changed.model ()
) :=
by decide

theorem html_attribute_link_only : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := some linkURI}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperImageAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_foreign_image : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := some {imageURI with elementNamespace := "svg"}}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperImageAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_literal_attribute : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := some {imageURI with name := "alt", use := .literal}}; ¬ ImproperImageAttributeScriptNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_no_attribute : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := none}; ImproperEncodedURISchemeNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_encoded_path : (
open CWE CWE.HTMLAttribute in let a := {changed with uri := some .path}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_encoded_query : (
open CWE CWE.HTMLAttribute in let a := {changed with uri := some .query}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_plain_scheme : (
open CWE CWE.HTMLAttribute in let a := {changed with uri := some .literal}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_non_executable_scheme : (
open CWE CWE.HTMLAttribute in let a := {changed with executableScheme := false}; ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_different_page : (
open CWE CWE.HTMLAttribute in let a := {changed with sitePage := "another"}; ¬ ImproperImageAttributeScriptNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_uncontrolled_site : (
open CWE CWE.HTMLAttribute in let a := {changed with activeAtSite := false}; ¬ ImproperImageAttributeScriptNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_same_reader : (
open CWE CWE.HTMLAttribute in let a := {changed with caption := {changed.caption with reader := "writer"}}; ¬ ImproperImageAttributeScriptNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_formatting : (
open CWE CWE.HTMLAttribute in let a := {changed with caption := {changed.caption with role := .formatting}}; ¬ ImproperImageAttributeScriptNeutralization a.model () ∧ ¬ ImproperAttributeScriptNeutralization a.model () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by decide

theorem html_attribute_script_role : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := some {linkURI with use := .script}}; ImproperAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_style_role : (
open CWE CWE.HTMLAttribute in let a := {changed with slot := some {linkURI with use := .style}}; ImproperAttributeScriptNeutralization a.model ()
) :=
by decide

theorem html_attribute_83_parent_only : (
open CWE CWE.HTMLAttribute in let a := {changed with activeAtSite := false}; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperAttributeScriptNeutralization a.model ()
) :=
by exact ⟨(by change CWE.HTMLAttribute.changed.caption.violation; decide), by decide⟩

theorem html_attribute_84_parent_only : (
open CWE CWE.HTMLAttribute in let a := {changed with activeAtSite := false}; ImproperNeutralizationDuringWebPageGeneration a.model.page () ∧ ¬ ImproperEncodedURISchemeNeutralization a.model ()
) :=
by exact ⟨(by change CWE.HTMLAttribute.changed.caption.violation; decide), by decide⟩

end VulnologyTests.Proofs.HtmlAttributeCaption
