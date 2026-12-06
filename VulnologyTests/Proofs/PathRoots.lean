import Vulnology.CWE.PathRoots

namespace VulnologyTests.Proofs.PathRoots

theorem root_slash_escape : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in SlashAbsolutePathTraversal (inputs context) "/secret"
) :=
CWE.RootPathExamples.slash_escapes

theorem root_backslash_escape : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in BackslashAbsolutePathTraversal (inputs context) "\\secret"
) :=
CWE.RootPathExamples.backslash_escapes

theorem root_drive_rooted : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal (inputs context) "C:\\secret"
) :=
CWE.RootPathExamples.rooted_drive_escapes

theorem root_drive_relative : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal (inputs context) "C:secret"
) :=
CWE.RootPathExamples.relative_drive_escapes

theorem root_drive_cwd : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in resolve context "C:secret" = ⟨.drive 2, ["secret", "elsewhere"]⟩ ∧ resolve context "C:secret" ≠ resolve context "C:\\secret"
) :=
CWE.RootPathExamples.relative_drive_uses_actual_cwd

theorem root_drive_case : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in CWE.PathRootSyntax.parse "c:secret" = CWE.PathRootSyntax.parse "C:secret" ∧ resolve context "c:secret" = resolve context "C:secret"
) :=
CWE.RootPathExamples.drive_letter_case_preserves_volume

theorem root_unc_escape : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in UNCSharePathTraversal (inputs context) "\\\\server\\share\\secret"
) :=
CWE.RootPathExamples.unc_share_escapes

theorem root_volume_identity : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ beneath context.root ⟨.drive 3, ["secret", "sandbox"]⟩
) :=
CWE.RootPathExamples.different_volume_is_not_beneath

theorem root_share_identity : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ beneath ⟨.share "server" "one", ["sandbox"]⟩ ⟨.share "server" "two", ["secret", "sandbox"]⟩
) :=
CWE.RootPathExamples.share_identity_matters

theorem root_confined_prefix : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ DriveLetterPathTraversal (inputs context) "C:\\sandbox\\secret"
) :=
CWE.RootPathExamples.recognized_directive_can_remain_confined

theorem root_incomplete_unc : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in CWE.PathRootSyntax.parse "\\\\server" = none
) :=
CWE.RootPathExamples.incomplete_unc_is_not_a_share_directive

theorem root_invalid_letter : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in CWE.PathRootSyntax.parse "1:secret" = none
) :=
CWE.RootPathExamples.invalid_volume_letter_is_not_recognized

theorem root_device_not_share : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in CWE.PathRootSyntax.parse "\\\\?\\C:\\secret" = none
) :=
CWE.RootPathExamples.device_namespace_is_not_a_unc_share

theorem root_incomplete_not_traversal : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ UNCSharePathTraversal (inputs context) "\\\\server"
) :=
CWE.RootPathExamples.incomplete_unc_cannot_establish_share_traversal

theorem root_slash_not_backslash : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ BackslashAbsolutePathTraversal (inputs context) "/secret"
) :=
CWE.RootPathExamples.slash_is_not_backslash_root

theorem root_unc_not_drive_root : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ¬ BackslashAbsolutePathTraversal (inputs context) "\\\\server\\share\\secret"
) :=
CWE.RootPathExamples.unc_is_not_current_drive_root

theorem root_parent_not_drive : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in RelativePathTraversal (paths context) "../secret" ∧ ¬ DriveLetterPathTraversal (inputs context) "../secret"
) :=
CWE.RootPathExamples.unprefixed_parent_is_not_drive_traversal

theorem root_literal_backslash : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in CWE.PathRootSyntax.parse "\\secret" = some ⟨.backslash, ["secret"]⟩ ∧ ¬ BackslashAbsolutePathTraversal literalInputs "\\secret"
) :=
CWE.RootPathExamples.lexical_backslash_is_not_a_root_effect

theorem root_guarded_all_inputs : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ∀ context input, ¬ PathTraversal (guardedPaths context) input
) :=
CWE.RootPathExamples.guarded_all_paths_safe

theorem root_guarded_all_forms : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ∀ context input, ¬ SlashAbsolutePathTraversal (guardedInputs context) input ∧ ¬ BackslashAbsolutePathTraversal (guardedInputs context) input ∧ ¬ DriveLetterPathTraversal (guardedInputs context) input ∧ ¬ UNCSharePathTraversal (guardedInputs context) input
) :=
CWE.RootPathExamples.guarded_all_directive_forms_safe

theorem root_component_only_guard : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in DriveLetterPathTraversal componentOnlyInputs "D:secret"
) :=
CWE.RootPathExamples.component_guard_misses_other_volume

theorem root_rooted_context : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ∀ context drive, anchor context (.drive drive true) = ⟨.drive drive, []⟩
) :=
CWE.RootPathExamples.rooted_drive_uses_volume_root

theorem root_relative_context : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ∀ context drive, anchor context (.drive drive false) = ⟨.drive drive, context.driveCwd drive⟩
) :=
CWE.RootPathExamples.relative_drive_uses_per_drive_cwd

theorem root_drive_bounded : (
open CWE CWE.PathRootSyntax CWE.RootPathExamples in ∀ (letter : Char) index, CWE.PathRootSyntax.driveIndex letter = some index → index < 26
) :=
by intro letter index recognized; exact CWE.PathRootSyntax.driveIndex_bounded recognized

theorem case_36_other_root_without_37 : (
open CWE CWE.RootPathExamples in AbsolutePathTraversal (paths context) "\\secret" ∧ ¬ SlashAbsolutePathTraversal (inputs context) "\\secret"
) :=
open CWE CWE.RootPathExamples in by
  refine ⟨backslashAbsolute_implies_absolutePathTraversal backslash_escapes, ?_⟩
  intro child
  have other := rootedInputTraversal_uses_recognized_anchor (recognized := ⟨.backslash, ["secret"]⟩) rfl child
  cases other

theorem case_37_to_36 : (
open CWE in ∀ {R T D : Type} {m : RootedPathInput R T D} {q : R}, SlashAbsolutePathTraversal m q → AbsolutePathTraversal m.restriction q
) :=
open CWE in slashAbsolute_implies_absolutePathTraversal

theorem case_36_other_root_without_38 : (
open CWE CWE.RootPathExamples in AbsolutePathTraversal (paths context) "/secret" ∧ ¬ BackslashAbsolutePathTraversal (inputs context) "/secret"
) :=
open CWE CWE.RootPathExamples in by
  refine ⟨slashAbsolute_implies_absolutePathTraversal slash_escapes, ?_⟩
  intro child
  have other := rootedInputTraversal_uses_recognized_anchor (recognized := ⟨.slash, ["secret"]⟩) rfl child
  cases other

theorem case_38_to_36 : (
open CWE in ∀ {R T D : Type} {m : RootedPathInput R T D} {q : R}, BackslashAbsolutePathTraversal m q → AbsolutePathTraversal m.restriction q
) :=
open CWE in backslashAbsolute_implies_absolutePathTraversal

theorem case_36_other_root_without_39 : (
open CWE CWE.RootPathExamples in AbsolutePathTraversal (paths context) "/secret" ∧ ¬ DriveLetterPathTraversal (inputs context) "/secret"
) :=
open CWE CWE.RootPathExamples in by
  refine ⟨slashAbsolute_implies_absolutePathTraversal slash_escapes, ?_⟩
  intro child
  have other := rootedInputTraversal_uses_recognized_anchor (recognized := ⟨.slash, ["secret"]⟩) rfl child
  obtain ⟨_, _, impossible⟩ := other
  cases impossible

theorem case_39_to_36 : (
open CWE in ∀ {R T D : Type} {m : RootedPathInput R T D} {q : R}, DriveLetterPathTraversal m q → AbsolutePathTraversal m.restriction q
) :=
open CWE in driveLetter_implies_absolutePathTraversal

theorem case_36_other_root_without_40 : (
open CWE CWE.RootPathExamples in AbsolutePathTraversal (paths context) "/secret" ∧ ¬ UNCSharePathTraversal (inputs context) "/secret"
) :=
open CWE CWE.RootPathExamples in by
  refine ⟨slashAbsolute_implies_absolutePathTraversal slash_escapes, ?_⟩
  intro child
  have other := rootedInputTraversal_uses_recognized_anchor (recognized := ⟨.slash, ["secret"]⟩) rfl child
  obtain ⟨_, _, impossible⟩ := other
  cases impossible

theorem case_40_to_36 : (
open CWE in ∀ {R T D : Type} {m : RootedPathInput R T D} {q : R}, UNCSharePathTraversal m q → AbsolutePathTraversal m.restriction q
) :=
open CWE in uncShare_implies_absolutePathTraversal

end VulnologyTests.Proofs.PathRoots
