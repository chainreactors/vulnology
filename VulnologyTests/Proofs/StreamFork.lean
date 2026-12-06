import Vulnology.CWE.StreamFork

namespace VulnologyTests.Proofs.StreamFork

theorem stream_fork_undetected_use : (
open CWE CWE.StreamFork in ImproperHandlingOfWindowsAlternateDataStreams sample.model ()
) :=
by decide

theorem stream_fork_prohibited_detected : (
open CWE CWE.StreamFork in let e := {sample with prevent := some true, detected := some true}; ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_detected_use : (
open CWE CWE.StreamFork in let e := {sample with detected := some true}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_unknown_audit : (
open CWE CWE.StreamFork in let e := {sample with detected := none}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_unknown_use : (
open CWE CWE.StreamFork in let e := {sample with used := none}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_proposed_selection : (
open CWE CWE.StreamFork in let e := {sample with used := some false}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_no_detection_obligation : (
open CWE CWE.StreamFork in let e := {sample with detect := some false}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_default_data : (
open CWE CWE.StreamFork in let e := {sample with part := some .ntfsUnnamed}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_wrong_fork : (
open CWE CWE.StreamFork in let e := {sample with part := some .hfsResource}; ¬ ImproperHandlingOfWindowsAlternateDataStreams e.model ()
) :=
by decide

theorem stream_fork_data_role : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsData}; ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_resource_role : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsResource}; ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_windows_kind : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .ntfsNamed}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_ordinary_spelling : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsData, special := false}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_listed_row : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsResource, listed := true}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_not_resolved : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsResource, resolved := false}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_not_supplied : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsData, supplied := false}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_missing_handling : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsData, handled := none}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_missing_policy : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsResource, policy := none}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_correct_selection : (
open CWE CWE.StreamFork in let e := {otherVirtual with part := some .hfsData, policy := some true}; ¬ ImproperHandlingOfHFSForkPaths e.model ()
) :=
by decide

theorem stream_fork_69_to_66 : (
open CWE CWE.StreamFork in ∀ {O N D R H : Type} (m : Model O N D R H) (o : O), ImproperHandlingOfWindowsAlternateDataStreams m o → m.reference.inScope o → (∀ r, m.failedADS o r → ∃ n, m.reference.supplied o n ∧ m.reference.resolves o n r ∧ ¬ m.directlySpecifies o (m.directory o n) n r ∧ ∃ h, m.observed o n h ∧ ¬ m.acceptable o n r h) → ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o
) :=
@CWE.StreamFork.windows_to_66

theorem stream_fork_handle_without_name : (
open CWE CWE.StreamFork in ImproperHandlingOfWindowsAlternateDataStreams sample.model () ∧ ¬ ImproperHandlingOfFileNamesThatIdentifyVirtualResources sample.model.toVirtualFileName ()
) :=
CWE.StreamFork.handle_only

theorem stream_fork_72_to_66 : (
open CWE CWE.StreamFork in ∀ {O N D R H : Type} (m : Model O N D R H) (o : O), ImproperHandlingOfHFSForkPaths m o → ImproperHandlingOfFileNamesThatIdentifyVirtualResources m.toVirtualFileName o
) :=
@CWE.StreamFork.hfs_to_66

theorem stream_fork_independent_kind : (
open CWE CWE.StreamFork in ImproperHandlingOfFileNamesThatIdentifyVirtualResources otherVirtual.model.toVirtualFileName () ∧ ¬ ImproperHandlingOfHFSForkPaths otherVirtual.model ()
) :=
CWE.StreamFork.independent_fork

end VulnologyTests.Proofs.StreamFork
