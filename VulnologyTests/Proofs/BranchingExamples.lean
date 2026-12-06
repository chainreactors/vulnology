import VulnologyExamples.BranchingExamples

namespace VulnologyTests.Proofs.BranchingExamples

theorem case_1075_mixed_location : (
CWE.UnconditionalControlTransferOutsideBranchingStructure CWE.BranchingExamples.mixed
) :=
by decide

theorem case_1075_ordinary_exits_and_conditional_branches_are_not_findings : (
¬ CWE.UnconditionalControlTransferOutsideBranchingStructure CWE.BranchingExamples.contained
) :=
by decide

theorem case_1075_existence_is_independent_of_count : (
CWE.UnconditionalControlTransferOutsideBranchingStructure CWE.BranchingExamples.soleOutside ∧ ¬ CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.soleOutside 1
) :=
by decide

theorem case_1119_contained_branches_count : (
CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.allInside 1
) :=
by decide

theorem case_1119_branches_at_maximum_are_allowed : (
¬ CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.mixed 2
) :=
by decide

theorem case_1119_nonbranch_transfers_do_not_count : (
¬ CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.contained 1
) :=
by decide

theorem case_1119_empty_inventory_under_zero_limit : (
¬ CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.empty 0
) :=
by decide

theorem case_1119_duplicate_site_identity_is_incomplete : (
¬ CWE.BranchingExamples.repeated.Complete ∧ ¬ CWE.ExcessiveUseOfUnconditionalBranching CWE.BranchingExamples.repeated 1
) :=
by decide

end VulnologyTests.Proofs.BranchingExamples
