import Vulnology.CWE.TemporaryPermissionsInterpretation

/-! Real scoped lower operations over one nonempty authoritative FileInfo Store.
No temporary acquisition or complete CWE coverage is claimed by these examples. -/
namespace CWE.TemporaryPermissionsRuntime.Examples

open TemporaryPermissions

private def fullRights : Rights := ⟨true, true, true⟩
private def readRights : Rights := ⟨true, false, false⟩
private def searchRights : Rights := ⟨false, false, true⟩
private def rootNode : FileInformationRuntime.Node := ⟨0, none, 0, .directory⟩
private def directoryNode : FileInformationRuntime.Node := ⟨1, some 0, 10, .directory⟩
private def fileNode : FileInformationRuntime.Node := ⟨2, some 1, 20, .data [99]⟩
private def store : FileInformationRuntime.Store := [rootNode, directoryNode, fileNode]
private def rootControl : NodeControl :=
  ⟨some .modeBits, some ⟨fullRights, fullRights, fullRights⟩, some 0, some 0⟩
private def readControl : NodeControl :=
  ⟨some .modeBits, some ⟨fullRights, readRights, readRights⟩, some 0, some 0⟩
private def searchControl : NodeControl :=
  ⟨some .modeBits, some ⟨fullRights, searchRights, searchRights⟩, some 0, some 0⟩
private def directory : Resource := ⟨7, store, [10], directoryNode⟩
private def file : Resource := ⟨7, store, [10, 20], fileNode⟩
private def readWithoutSearch : Environment :=
  { routes := [([], .direct), ([10], .direct), ([10, 20], .direct)]
    controls := [(0, rootControl), (1, readControl), (2, readControl)]
    memberships := [((1, 0), false)]
    fileIntent := [((1, 2, .read), false)]
    exposureIntent := [((1, 2, .existence), false)] }
private def searchWithoutRead : Environment :=
  { readWithoutSearch with
    controls := [(0, rootControl), (1, searchControl), (2, readControl)] }
private def ownerWithoutGroup : Environment :=
  { readWithoutSearch with
    controls := [(2, {readControl with group := none})]
    memberships := [] }

theorem actual_directory_read_without_target_search_returns_the_real_filename :
    (listDirectory readWithoutSearch 1 directory).map (fun result => result.artifact.values) =
      .ok [20] := by
  rfl

theorem configured_file_read_grant_survives_a_blocked_ancestor :
    (configuredPermission readWithoutSearch 1 file .read).map
      PermissionObservation.granted = .ok true := by
  rfl

theorem actual_file_read_is_blocked_at_the_real_ancestor_search_check :
    readFile readWithoutSearch 1 file = .error (.denied 1 1 .searchOrExecute) := by
  rfl

theorem actual_search_without_directory_read_can_read_the_known_file :
    (readFile searchWithoutRead 1 file).map (fun result => result.artifact.values) =
      .ok [99] := by
  rfl

theorem actual_search_without_directory_read_cannot_list_names :
    listDirectory searchWithoutRead 1 directory = .error (.denied 1 1 .read) := by
  rfl

theorem unknown_group_membership_is_not_a_default_other_class :
    configuredPermission {readWithoutSearch with memberships := []} 1 file .read =
      .error (.unknownMembership 1 0) := by
  rfl

theorem owner_checks_do_not_consume_group_or_membership_metadata :
    (configuredPermission ownerWithoutGroup 0 file .read).map
      PermissionObservation.granted = .ok true := by
  rfl

theorem duplicate_equal_membership_is_still_ambiguous :
    configuredPermission
      {readWithoutSearch with memberships := [((1, 0), false), ((1, 0), false)]}
      1 file .read = .error (.ambiguousMembership 1 0) := by
  rfl

theorem unknown_exposure_intent_remains_an_explicit_error :
    intendedExposure {readWithoutSearch with exposureIntent := []} 1 file .existence =
      .error (.unknownExposureIntent 1 2 .existence) := by
  rfl

theorem duplicate_equal_file_intent_is_not_selected :
    intendedFileAction
      {readWithoutSearch with fileIntent := [((1, 2, .read), false), ((1, 2, .read), false)]}
      1 file .read = .error (.ambiguousFileIntent 1 2 .read) := by
  rfl

theorem forged_node_identity_is_rejected_by_the_original_resolution :
    configuredPermission readWithoutSearch 1
      {file with node := {fileNode with id := 99}} .read = .error .inconsistentResource := by
  rfl

theorem unsupported_acl_is_not_silently_ignored :
    configuredPermission
      {readWithoutSearch with controls := [(2, {readControl with
        scheme := some (.extended .accessControlList)})]} 1 file .read =
      .error (.mode 2 (.unsupportedControl .accessControlList)) := by
  rfl

theorem ancestor_walk_does_not_require_unrelated_prefix_route_entries :
    (readFile {searchWithoutRead with routes := [([10, 20], .direct)]} 1 file).map
      (fun result => result.artifact.values) = .ok [99] := by
  rfl

theorem unknown_file_intent_is_not_a_denial_or_an_approval :
    intendedFileAction {readWithoutSearch with fileIntent := []} 1 file .read =
      .error (.unknownFileIntent 1 2 .read) := by
  rfl

theorem unknown_mode_is_reported_before_an_unknown_owner :
    configuredPermission
      {readWithoutSearch with controls := [(2, {readControl with mode := none, owner := none})]}
      1 file .read = .error (.unknownMode 2) := by
  rfl

theorem equal_duplicate_control_metadata_remains_ambiguous :
    configuredPermission {readWithoutSearch with controls := [(2, readControl), (2, readControl)]}
      1 file .read = .error (.ambiguousControl 2) := by
  rfl

theorem duplicate_routes_preserve_the_original_typed_alias_error :
    configuredPermission
      {readWithoutSearch with routes := [([10, 20], .direct), ([10, 20], .direct)]}
      1 file .read = .error (.file .ambiguousAlias) := by
  rfl

theorem original_single_hop_alias_resolves_to_the_same_real_file :
    resolveResource
      {searchWithoutRead with routes := [([30], .alias [10, 20]), ([10, 20], .direct)]}
      7 store [30] = .ok file := by
  rfl

end CWE.TemporaryPermissionsRuntime.Examples
