import VulnologyExamples.DeadStoreExamples

namespace VulnologyTests.Proofs.DeadStoreExamples

theorem case_563_certificate_implies_nonuse : (
∀ (input : CWE.DeadStore.Source.Inventory) (certificate : CWE.DeadStore.Source.Certificate), input.certifies certificate → CWE.AssignmentWithoutUse input.execution certificate.statement certificate.binding
) :=
by intro input certificate checked; exact CWE.DeadStore.Source.Inventory.deadStore checked

theorem case_563_replacement : (
CWE.AssignmentWithoutUse CWE.DeadStore.Examples.replaced.execution 2 2
) :=
by exact CWE.DeadStore.Source.Inventory.deadStore (certificate := CWE.DeadStore.Examples.first) (by decide)

theorem case_563_scope_exit : (
CWE.AssignmentWithoutUse CWE.DeadStore.Examples.scopeExit.execution 2 2
) :=
by exact CWE.DeadStore.Source.Inventory.deadStore (certificate := ⟨2, 2, 2, [1]⟩) (by decide)

theorem case_563_shadow : (
CWE.AssignmentWithoutUse CWE.DeadStore.Examples.shadow.execution 2 2
) :=
by exact CWE.DeadStore.Source.Inventory.deadStore (certificate := ⟨2, 2, 2, [6, 8, 1]⟩) (by decide)

theorem case_563_cycle : (
CWE.AssignmentWithoutUse CWE.DeadStore.Examples.cycle.execution 2 2
) :=
by exact CWE.DeadStore.Source.Inventory.deadStore (certificate := CWE.DeadStore.Examples.first) (by decide)

theorem case_563_self_read_is_live : (
¬ CWE.AssignmentWithoutUse CWE.DeadStore.Examples.selfRead.execution 2 2
) :=
by intro dead; exact dead.2 CWE.DeadStore.Examples.selfRead_is_live

theorem case_563_branch_read_is_live : (
¬ CWE.AssignmentWithoutUse CWE.DeadStore.Examples.readBranch.execution 2 2
) :=
by intro dead; exact dead.2 CWE.DeadStore.Examples.branch_is_live

theorem case_563_omit_successor : (
¬ CWE.DeadStore.Examples.replaced.certifies (⟨2, 2, 2, []⟩)
) :=
by decide

theorem case_563_omit_live_branch : (
¬ CWE.DeadStore.Examples.readBranch.certifies (CWE.DeadStore.Examples.first)
) :=
by decide

theorem case_563_self_read_certificate : (
¬ CWE.DeadStore.Examples.selfRead.certifies (CWE.DeadStore.Examples.first)
) :=
by decide

theorem case_563_fake_binding : (
¬ CWE.DeadStore.Examples.replaced.certifies (⟨2, 3, 2, [6]⟩)
) :=
by decide

theorem case_563_fake_assignment : (
¬ CWE.DeadStore.Examples.replaced.certifies (⟨3, 2, 3, []⟩)
) :=
by decide

theorem case_563_shadow_cannot_kill_outer : (
¬ CWE.DeadStore.Examples.shadow.certifies (CWE.DeadStore.Examples.first)
) :=
by decide

end VulnologyTests.Proofs.DeadStoreExamples
