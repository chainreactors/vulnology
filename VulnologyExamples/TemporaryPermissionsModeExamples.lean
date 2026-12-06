import Vulnology.CWE.TemporaryPermissionsMode

namespace CWE.TemporaryPermissions.ModeExamples

private def effectiveDigits (requestedOwner requestedGroup requestedOther
    maskOwner maskGroup maskOther : Nat) : Except ModeError Mode := do
  let requested ← Mode.fromOctalDigits requestedOwner requestedGroup requestedOther
  let mask ← Mode.fromOctalDigits maskOwner maskGroup maskOther
  let result ← creationMode .modeBits (some (.explicit requested)) none (some mask)
  pure result.effective

theorem requested_0666_umask_0022_is_0644 :
    effectiveDigits 6 6 6 0 2 2 = Mode.fromOctalDigits 6 4 4 := by
  rfl

theorem requested_0666_umask_0077_is_0600 :
    effectiveDigits 6 6 6 0 7 7 = Mode.fromOctalDigits 6 0 0 := by
  rfl

theorem explicit_0600_with_umask_0022_remains_0600 :
    effectiveDigits 6 0 0 0 2 2 = Mode.fromOctalDigits 6 0 0 := by
  rfl

theorem octal_digit_does_not_wrap :
    Mode.fromOctalDigits 6 8 4 = .error (.invalidOctalDigit .group 8) := by
  rfl

theorem zero_mode_never_implicitly_grants_its_owner_read :
    (do let mode ← Mode.fromOctalDigits 0 0 0
        mode.permitsActor 10 10 none .read) = .ok false := by
  rfl

theorem owner_does_not_inherit_broader_other_rights :
    (do let mode ← Mode.fromOctalDigits 0 0 4
        mode.permitsActor 10 10 none .read) = .ok false := by
  rfl

theorem group_member_does_not_inherit_broader_other_rights :
    (do let mode ← Mode.fromOctalDigits 6 0 4
        mode.permitsActor 20 10 (some true) .read) = .ok false := by
  rfl

theorem known_nonmember_uses_actual_other_rights :
    (do let mode ← Mode.fromOctalDigits 6 0 4
        mode.permitsActor 20 10 (some false) .read) = .ok true := by
  rfl

theorem unknown_membership_is_not_a_default_permission_decision :
    (do let mode ← Mode.fromOctalDigits 6 0 4
        mode.permitsActor 20 10 none .read) = .error .unknownGroupMembership := by
  rfl

theorem unknown_requested_mode_does_not_select_a_known_api_default :
    (do let mode ← Mode.fromOctalDigits 6 6 6
        let mask ← Mode.fromOctalDigits 0 2 2
        creationMode .modeBits none (some mode) (some mask)) =
      .error .unknownRequestedMode := by
  rfl

theorem selected_api_default_must_actually_be_known :
    (do let mask ← Mode.fromOctalDigits 0 2 2
        creationMode .modeBits (some .apiDefault) none (some mask)) =
      .error .unknownDefaultMode := by
  rfl

theorem unknown_umask_is_not_zero :
    (do let mode ← Mode.fromOctalDigits 6 6 6
        creationMode .modeBits (some (.explicit mode)) none none) =
      .error .unknownUmask := by
  rfl

theorem acl_is_explicitly_unsupported_even_with_all_mode_metadata :
    (do let mode ← Mode.fromOctalDigits 6 6 6
        let mask ← Mode.fromOctalDigits 0 2 2
        creationMode (.extended .accessControlList)
          (some (.explicit mode)) none (some mask)) =
      .error (.unsupportedControl .accessControlList) := by
  rfl

theorem sticky_semantics_are_not_silently_ignored :
    creationMode (.extended .stickyDirectory) none none none =
      .error (.unsupportedControl .stickyDirectory) := by
  rfl

theorem read_permission_does_not_imply_search :
    (do let mode ← Mode.fromOctalDigits 7 0 4
        pure ((mode.other.permits .read), (mode.other.permits .searchOrExecute))) =
      .ok (true, false) := by
  rfl

theorem search_permission_does_not_imply_read :
    (do let mode ← Mode.fromOctalDigits 7 0 1
        pure ((mode.other.permits .read), (mode.other.permits .searchOrExecute))) =
      .ok (false, true) := by
  rfl

end CWE.TemporaryPermissions.ModeExamples
