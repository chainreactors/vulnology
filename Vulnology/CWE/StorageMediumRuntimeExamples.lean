import Vulnology.CWE.StorageMediumFixtures
import Vulnology.CWE.StorageMediumSourceExamples.RawPassword
import Vulnology.CWE.StorageMediumSourceExamples.SealedPassword
import Vulnology.CWE.StorageMediumSourceExamples.RawFile
import Vulnology.CWE.StorageMediumSourceExamples.SealedFile
import Vulnology.CWE.StorageMediumSourceExamples.RawRegistry
import Vulnology.CWE.StorageMediumSourceExamples.SealedRegistry
import Vulnology.CWE.StorageMediumSourceExamples.RawMemory
import Vulnology.CWE.StorageMediumSourceExamples.SealedMemory
import Vulnology.CWE.StorageMediumSourceExamples.RawGui
import Vulnology.CWE.StorageMediumSourceExamples.SealedGui
import Vulnology.CWE.StorageMediumSourceExamples.RawExecutable
import Vulnology.CWE.StorageMediumSourceExamples.SealedExecutable
import Vulnology.CWE.StorageMediumSourceExamples.AbsentNativeAcl
import Vulnology.CWE.StorageMediumSourceExamples.PresentNativeAcl
import Vulnology.CWE.StorageMediumSourceExamples.SealedUnauthorizedErase
import Vulnology.CWE.StorageMediumSourceExamples.ExternalDenial

namespace CWE.StorageMediumRuntimeExamples

open StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem initial_password_storage_needs_no_sensitivity_or_login :
    (evaluate passwordOnly).error = none ∧
    (evaluate passwordOnly).state.toOption.map (fun state => state.checks.length) = some 1 := by
  simp only [StorageMediumStages.passwordOnly_evaluate]
  exact ⟨rfl,rfl⟩


theorem actual_password_compare_and_update_read_and_write_same_file :
    (evaluate passwordUse).error = none ∧
    (evaluate passwordUse).state.toOption.map (fun state => state.comparisons.map Comparison.matched) = some [true] ∧
    (evaluate passwordUse).state.toOption.map (fun state => state.world.passwords.map
      fun passwords => passwords.map Password.current) = some (some [8]) := by
  simp only [StorageMediumStages.passwordUse_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem password_history_keeps_original_setting_after_real_update :
    (evaluate historicalPassword).error = none ∧
    (evaluate historicalPassword).state.toOption.map (fun state => state.checks.map
      fun checked => (checked.storage.resource.version,checked.storage.carrier.information)) = some [(0,7),(1,8)] := by
  simp only [StorageMediumStages.historicalPassword_evaluate]
  exact ⟨rfl,rfl⟩


theorem initial_setting_is_actually_comparable_without_a_change :
    (evaluate initialPasswordCompare).state.toOption.map
      (fun state => state.comparisons.map Comparison.matched) = some [true] := by
  simp only [StorageMediumStages.initialPasswordCompare_evaluate]
  exact rfl


theorem no_native_acl_and_external_denial_are_independent :
    (evaluate nativeCheck).error = none ∧
    (evaluate nativeCheck).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.nativeACL,.access] := by
  simp only [StorageMediumStages.nativeCheck_evaluate]
  exact ⟨rfl,rfl⟩


theorem sealed_erase_access_check_does_not_require_plaintext_or_keys :
    (evaluate eraseAccess).error = none ∧
    (evaluate eraseAccess).state.toOption.map (fun state => state.world.store) = sealed.store := by
  simp only [StorageMediumStages.eraseAccess_evaluate]
  exact ⟨rfl,rfl⟩


theorem unknown_native_acl_is_error_after_preserving_actual_storage :
    (evaluate unknownNative).error = some .unknownNativeACL ∧
    (evaluate unknownNative).state.toOption.map (fun state => state.world.store) = sealed.store ∧
    (evaluate unknownNative).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.failed .unknownNativeACL] := by
  simp only [StorageMediumStages.unknownNative_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem missing_sensitivity_does_not_rollback_prior_storage_or_run_suffix :
    (evaluate unknownSensitivity).error = some .unknownSensitivity ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.world.version) = some 1 ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.world.store) = sealed.store ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.stored,.completed (.command 0),
        .started (.command 1),.failed .unknownSensitivity] := by
  simp only [StorageMediumStages.unknownSensitivity_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩


theorem raw_read_yields_stored_handle_and_recovery_error_retains_it :
    (evaluate rawSealed).error = some .unknownKeys ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.recoveries.length) = some 0 ∧
    (evaluate rawSealed).state.toOption.map (fun state => state.trace) =
      some [.started .initialStorage,.initialStorage,.completed .initialStorage,
        .started (.command 0),.read,.completed (.command 0),
        .started (.command 1),.failed .unknownKeys] := by
  simp only [StorageMediumStages.rawSealed_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩


theorem registry_facade_really_removes_same_checked_node :
    (evaluate registryUse).error = some (.file .unknownPath) ∧
    (evaluate registryUse).state.toOption.map (fun state => state.world.store) = some [⟨0,none,0,.directory⟩] ∧
    (evaluate registryUse).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.registry] := by
  simp only [StorageMediumStages.registryUse_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem registry_facade_really_sets_and_reads_actual_alias_target :
    (evaluate registrySetRead).error = none ∧
    (evaluate registrySetRead).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate registrySetRead).state.toOption.map (fun state => state.world.store) = sealed.store := by
  simp only [StorageMediumStages.registrySetRead_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem registry_root_label_does_not_manufacture_a_managed_value :
    (evaluate bareRegistryLabel).error = some .notRegistryValue := by
  simp only [StorageMediumStages.bareRegistryLabel_evaluate]
  exact rfl


theorem registry_alias_escape_is_rejected_with_prior_binding_retained :
    (evaluate registryEscape).error = some .registryEscape ∧
    (evaluate registryEscape).state.toOption.map (fun state => state.world.version) = some 1 := by
  simp only [StorageMediumStages.registryEscape_evaluate]
  exact ⟨rfl,rfl⟩


theorem masked_widget_renders_from_actual_unchanged_buffer :
    (evaluate widgetUse).error = none ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[700]] ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.rendered.map Rendered.words) = some [[0]] ∧
    (evaluate widgetUse).state.toOption.map (fun state => state.world.heap.resources.map
      TypedResourceProtocol.Resource.words) = some [[700]] := by
  simp only [StorageMediumStages.widgetUse_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩


theorem actual_widget_binding_has_overlapping_gui_and_memory_roles :
    (evaluate widgetChecks).error = none ∧
    (evaluate widgetChecks).state.toOption.map (fun state => state.checks.map Checked.focus) = some [.gui,.memory] := by
  simp only [StorageMediumStages.widgetChecks_evaluate]
  exact ⟨rfl,rfl⟩


theorem widget_set_really_overwrites_backing_words :
    (evaluate widgetRewrite).error = none ∧
    (evaluate widgetRewrite).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] := by
  simp only [StorageMediumStages.widgetRewrite_evaluate]
  exact ⟨rfl,rfl⟩


theorem removing_widget_releases_lifetime_but_does_not_claim_physical_zeroization :
    (evaluate widgetRemove).error = some .unknownWidget ∧
    (evaluate widgetRemove).state.toOption.map (fun state => state.world.heap.resources.map
      fun resource => (resource.live,resource.words)) = some [(false,[700])] ∧
    (evaluate widgetRemove).state.toOption.map (fun state => state.checks.length) = some 1 := by
  simp only [StorageMediumStages.widgetRemove_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem executable_is_real_runnable_source_and_is_also_a_file :
    (evaluate executable).error = none ∧
    (evaluate executable).state.toOption.map (fun state => state.images.map Image.output) = some [[0]] ∧
    (evaluate executable).state.toOption.map (fun state => state.checks.map Checked.focus) =
      some [.executable,.executable,.file,.file] := by
  simp only [StorageMediumStages.executable_evaluate]
  exact ⟨rfl,rfl,rfl⟩


theorem data_body_and_budget_failure_are_explicit :
    (evaluate dataImage).error = some (.file .notExecutable) ∧
    (evaluate zeroBudgetImage).error = some (.file .executionBudget) := by
  simp only [StorageMediumStages.dataImage_evaluate, StorageMediumStages.zeroBudgetImage_evaluate]
  exact ⟨rfl,rfl⟩



theorem failed_command_has_exact_original_frame_and_unexecuted_suffix :
    (evaluate unknownSensitivity).continuation = .commandStopped 1 [.remove (.file [10])] ∧
    (evaluate unknownSensitivity).input = unknownSensitivity ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.failureAt) = some (some (.command 1)) ∧
    (evaluate unknownSensitivity).state.toOption.map (fun state => state.frames.map OperationFrame.position) =
      some [.initialStorage,.initialStorage,.command 0,.command 0,.command 1,.command 1] := by
  simp only [StorageMediumStages.unknownSensitivity_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩


theorem failed_initial_allocation_keeps_original_suffix_and_prior_heap :
    (evaluate allocationFailure).continuation = .allocationStopped 1 [⟨1,.structure 1,1,[701]⟩] [.bindWidget 5 pointer false] ∧
    (evaluate allocationFailure).error = some (.heap .addressInUse) ∧
    (evaluate allocationFailure).state.toOption.map (fun state => state.world.heap.resources.map
      fun resource => (resource.address,resource.words)) = some [(0,[700])] ∧
    (evaluate allocationFailure).state.toOption.map (fun state => state.world.heap.audit.map TypedResourceProtocol.Audit.outcome) =
      some [.originated,.error .addressInUse] := by
  simp only [StorageMediumStages.allocationFailure_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Node ids are reusable, while complete resource versions and snapshots
keep historical weakness evidence attached to the original stored object. -/
theorem recreate_same_node_id_is_a_new_snapshot :
    (evaluate recreatedFile).error = none ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.checks.map
      fun checked => (checked.storage.resource.version,checked.storage.carrier)) =
      some [(0,.clear 7),(2,.idealSealed 50 7)] ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.world.filePaths) = some [(1,[10])] ∧
    (evaluate recreatedFile).state.toOption.map (fun state => state.checks.map
      fun checked => checked.storage.snapshot.store) = some
      [StorageMediumBoundaryExamples.store, sealed.store.get (by rfl)] := by
  simp only [StorageMediumStages.recreatedFile_evaluate]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem actual_cleartext_read_recovers_information_and_sealed_read_does_not :
    (evaluate unauthorizedRead).error = none ∧
    (evaluate unauthorizedRead).state.toOption.map (fun state => state.recoveries.map Recovery.values) = some [[7]] ∧
    (evaluate sealedReadable).error = none ∧
    (evaluate sealedReadable).state.toOption.map (fun state => state.readings.map Reading.handles) = some [[900]] ∧
    (evaluate sealedReadable).state.toOption.map (fun state => state.recoveries.map Recovery.values) = some [[]] := by
  simp only [StorageMediumStages.unauthorizedRead_evaluate,StorageMediumStages.sealedReadable_evaluate]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem sealed_password_with_actual_key_is_still_usable :
    (evaluate sealedPasswordCompare).error = none ∧
    (evaluate sealedPasswordCompare).state.toOption.map
      (fun state => state.comparisons.map Comparison.matched) = some [true] ∧
    (evaluate sealedPasswordCompare).state.toOption.map
      (fun state => state.checks.map Checked.focus) = some [.password] := by
  simp only [StorageMediumStages.sealedPasswordCompare_evaluate]
  exact ⟨rfl,rfl,rfl⟩

end CWE.StorageMediumRuntimeExamples
