import VulnologyExamples.SelfModifyingCodeExamples

namespace VulnologyTests.Proofs.SelfModifyingCodeExamples

theorem case_1123_distinct_published_edits_exceed_limit : (
CWE.ExcessiveUseOfSelfModifyingCode CWE.SelfModifyingCode.Examples.approval [CWE.SelfModifyingCode.Examples.first, CWE.SelfModifyingCode.Examples.second]
) :=
by decide

theorem case_1123_exactly_at_limit : (
CWE.CodeComplexityWithinLimit (CWE.SelfModifyingCode.count (Event := Nat) (Revision := Nat) 1) (fun (actual limit : Nat) => limit < actual) [CWE.SelfModifyingCode.Examples.first] 1
) :=
by decide

theorem case_1123_exclude_other_owners : (
CWE.SelfModifyingCode.count 1 [CWE.SelfModifyingCode.Examples.external, CWE.SelfModifyingCode.Examples.other] = .ok 0
) :=
rfl

theorem case_1123_exclude_unpublished_unchanged_and_data : (
CWE.SelfModifyingCode.count 1 [CWE.SelfModifyingCode.Examples.noOp, CWE.SelfModifyingCode.Examples.staged, CWE.SelfModifyingCode.Examples.dataOnly, CWE.SelfModifyingCode.Examples.rejected] = .ok 0
) :=
rfl

theorem case_1123_replay_is_not_another_observation : (
CWE.SelfModifyingCode.count 1 [CWE.SelfModifyingCode.Examples.first, CWE.SelfModifyingCode.Examples.first] = .error (.duplicateObservation 0)
) :=
rfl

end VulnologyTests.Proofs.SelfModifyingCodeExamples
