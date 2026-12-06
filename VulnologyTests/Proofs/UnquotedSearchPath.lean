import Vulnology.CWE.UnquotedSearchPath

namespace VulnologyTests.Proofs.UnquotedSearchPath

theorem case_428_unused_search : (
open CWE CWE.SearchPathSyntax in ∀ {O C L : Type} [DecidableEq L] {s : SearchOrder O C L} {o c}, s.path o c = none → ∀ fields, ¬ UnquotedSearchPathOrElement s o c fields
) :=
by intro O C L dec s o c absent fields; exact CWE.SearchPathSyntax.unused absent fields

end VulnologyTests.Proofs.UnquotedSearchPath
