import VulnologyExamples.RegexAnchorExamples

namespace VulnologyTests.Proofs.RegexAnchorExamples

theorem case_777_search : (
open CWE CWE.RegexAnchors in RegularExpressionWithoutAnchors searched ()
) :=
CWE.RegexAnchors.search_omits

theorem case_777_prefix : (
open CWE CWE.RegexAnchors in RegularExpressionWithoutAnchors prefixed ()
) :=
CWE.RegexAnchors.prefix_omits_end

theorem case_777_broad_fullmatch : (
open CWE CWE.RegexAnchors in PermissiveRegularExpression tooBroad.restriction () ∧ ¬ RegularExpressionWithoutAnchors tooBroad ()
) :=
CWE.RegexAnchors.permissive_fullmatch

end VulnologyTests.Proofs.RegexAnchorExamples
