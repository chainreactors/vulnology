import VulnologyExamples.UnquotedPathExamples

namespace VulnologyTests.Proofs.UnquotedPathExamples

theorem case_428_unprotected_active_separator : (
open CWE CWE.SearchPathSyntax CWE.SearchPathSyntax.Examples in UnquotedSearchPathOrElement (uses ["north","annex"]) () () [field]
) :=
CWE.SearchPathSyntax.Examples.split_path

theorem case_428_quoted_single_element : (
open CWE CWE.SearchPathSyntax CWE.SearchPathSyntax.Examples in ¬ UnquotedSearchPathOrElement (uses ["north annex"]) () () [quoted]
) :=
CWE.SearchPathSyntax.Examples.qualified

theorem case_428_ordinary_whitespace : (
open CWE CWE.SearchPathSyntax CWE.SearchPathSyntax.Examples in ¬ UnquotedSearchPathOrElement (uses ["north annex"]) () () [noSplit]
) :=
CWE.SearchPathSyntax.Examples.inert

theorem case_428_other_search_order : (
open CWE CWE.SearchPathSyntax CWE.SearchPathSyntax.Examples in ¬ UnquotedSearchPathOrElement (uses ["east"]) () () [field]
) :=
CWE.SearchPathSyntax.Examples.unrelated_use

theorem case_428_without_668 : (
open CWE CWE.SearchPathSyntax CWE.SearchPathSyntax.Examples in ∀ (p : ControlSphereExposure Unit Unit Unit String Unit), UnquotedSearchPathOrElement (uses ["north","annex"]) () () [field] ∧ ¬ ExposureOfResourceToWrongSphere (delivery p (fun _ => (none : Option (String × String)))) ()
) :=
CWE.SearchPathSyntax.Examples.without_exposure

end VulnologyTests.Proofs.UnquotedPathExamples
