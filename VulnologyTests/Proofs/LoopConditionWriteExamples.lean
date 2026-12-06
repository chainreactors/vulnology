import VulnologyExamples.LoopConditionWriteExamples

namespace VulnologyTests.Proofs.LoopConditionWriteExamples

theorem case_1095_same_binding : (
CWE.LoopConditionValueUpdated [CWE.LoopConditionWrite.Examples.sameBinding]
) :=
by decide

theorem case_1095_shadowed_write : (
¬ CWE.LoopConditionValueUpdated [CWE.LoopConditionWrite.Examples.shadowed]
) :=
by decide

theorem case_1095_no_cross_loop_pair : (
¬ CWE.LoopConditionValueUpdated [CWE.LoopConditionWrite.Examples.readOnly, CWE.LoopConditionWrite.Examples.separateWriter]
) :=
by decide

theorem case_1095_match_any_dependency : (
CWE.LoopConditionValueUpdated [CWE.LoopConditionWrite.Examples.oneOfSeveral]
) :=
by decide

end VulnologyTests.Proofs.LoopConditionWriteExamples
