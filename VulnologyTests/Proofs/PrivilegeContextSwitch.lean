import Vulnology.Mod.PrivilegeContextSwitch

namespace VulnologyTests.Proofs.PrivilegeContextSwitch

theorem privilege_context_repaired : (
open CWE CWE.PrivilegeContextExamples in ∀ request, ¬ PrivilegeContextSwitchError (switching repaired) request
) :=
CWE.PrivilegeContextExamples.repaired_excludes_switch_error

theorem privilege_context_different_authority : (
open CWE CWE.PrivilegeContextExamples in ∀ run, (switching run).DifferentAuthority lateral
) :=
CWE.PrivilegeContextExamples.lateral_authority_differs

theorem privilege_context_stale : (
open CWE CWE.PrivilegeContextExamples in PrivilegeContextSwitchError (switching stale) lateral
) :=
CWE.PrivilegeContextExamples.stale_context_error

theorem privilege_context_final_correct : (
open CWE CWE.PrivilegeContextExamples in ∀ request, transient request .completed = repaired request .completed
) :=
CWE.PrivilegeContextExamples.transient_final_correct

theorem privilege_context_transient : (
open CWE CWE.PrivilegeContextExamples in PrivilegeContextSwitchError (switching transient) lateral
) :=
CWE.PrivilegeContextExamples.transient_context_error

theorem privilege_context_excess : (
open CWE CWE.PrivilegeContextExamples in PrivilegeContextSwitchError (switching excess) lateral
) :=
CWE.PrivilegeContextExamples.excess_context_error

theorem privilege_context_lost_destination_right : (
open CWE CWE.PrivilegeContextExamples in ImproperPrivilegeManagement ((switching stale).management lateral .completed) ()
) :=
CWE.PrivilegeContextExamples.missing_destination_right

theorem privilege_context_identical : (
open CWE CWE.PrivilegeContextExamples in ∀ run (request : Request), ¬ PrivilegeContextSwitchError (switching run) { request with destination := request.source }
) :=
CWE.PrivilegeContextExamples.identical_context_no_switch

theorem privilege_context_same_authority : (
open CWE CWE.PrivilegeContextExamples in ∀ run, ¬ PrivilegeContextSwitchError (switching run) ⟨0, 1, [7], [7]⟩
) :=
CWE.PrivilegeContextExamples.same_authority_no_switch_defect

theorem privilege_context_no_switch : (
open CWE CWE.PrivilegeContextExamples in ∀ run request, ¬ PrivilegeContextSwitchError { switching run with occurred := fun _ => False } request
) :=
CWE.PrivilegeContextExamples.no_switch_no_270

theorem privilege_context_no_moment : (
open CWE CWE.PrivilegeContextExamples in ∀ run request, ¬ PrivilegeContextSwitchError { switching run with during := fun _ _ => False } request
) :=
CWE.PrivilegeContextExamples.unobserved_moment_no_270

theorem privilege_context_final_only_insufficient_scope : (
open CWE CWE.PrivilegeContextExamples in ¬ PrivilegeContextSwitchError { switching transient with during := fun _ stage => stage = .completed } lateral
) :=
CWE.PrivilegeContextExamples.final_only_misses_transient

end VulnologyTests.Proofs.PrivilegeContextSwitch
