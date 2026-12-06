import VulnologyExamples.ProhibitedCodeExamples

namespace VulnologyTests.Proofs.ProhibitedCodeExamples

theorem case_1177_explicit_prohibited_function_used : (
CWE.UseOfProhibitedCode CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.prohibitedFunction]
) :=
by decide

theorem case_1177_revision_and_kind_are_part_of_identity : (
CWE.ProhibitedCode.AllUsesPermitted CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.otherRevision, CWE.ProhibitedCode.Examples.otherKind]
) :=
by decide

theorem case_1177_library_prohibition_applies_only_in_scope : (
CWE.UseOfProhibitedCode CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.prohibitedLibrary] ∧ ¬ CWE.UseOfProhibitedCode CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.otherScope]
) :=
by decide

theorem case_1177_unclassified_is_not_permitted : (
¬ CWE.ProhibitedCode.AllUsesPermitted CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.unclassified]
) :=
by decide

theorem case_1177_conflicting_rule_is_not_an_explicit_prohibition : (
¬ CWE.UseOfProhibitedCode CWE.ProhibitedCode.Examples.conflict [CWE.ProhibitedCode.Examples.prohibitedFunction]
) :=
by decide

theorem case_1177_unclassified_does_not_erase_proven_use : (
CWE.UseOfProhibitedCode CWE.ProhibitedCode.Examples.policy [CWE.ProhibitedCode.Examples.unclassified, CWE.ProhibitedCode.Examples.prohibitedFunction]
) :=
by decide

end VulnologyTests.Proofs.ProhibitedCodeExamples
