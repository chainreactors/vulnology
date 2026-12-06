import VulnologyExamples.RedundantCodeExamples

namespace VulnologyTests.Proofs.RedundantCodeExamples

theorem case_1041_copied_nonempty_fragment : (
CWE.UseOfRedundantCode CWE.RedundantCode.Examples.first CWE.RedundantCode.Examples.copy
) :=
by decide

theorem case_1041_different_tokens : (
¬ CWE.UseOfRedundantCode CWE.RedundantCode.Examples.first CWE.RedundantCode.Examples.changed
) :=
by decide

theorem case_1041_requires_distinct_callables : (
¬ CWE.UseOfRedundantCode CWE.RedundantCode.Examples.first CWE.RedundantCode.Examples.first
) :=
by decide

theorem case_1041_empty_fragments_are_not_code : (
¬ CWE.UseOfRedundantCode CWE.RedundantCode.Examples.emptyFirst CWE.RedundantCode.Examples.emptySecond
) :=
by decide

end VulnologyTests.Proofs.RedundantCodeExamples
