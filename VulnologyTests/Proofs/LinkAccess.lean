import Vulnology.Mod.LinkAccess

namespace VulnologyTests.Proofs.LinkAccess

theorem link_unix_hard : (
open CWE CWE.LinkExamples in UnixHardLinkAccess (unguarded .unix) "hard"
) :=
CWE.LinkExamples.unix_hard_link

theorem link_windows_hard : (
open CWE CWE.LinkExamples in WindowsHardLinkAccess (unguarded .windows) "hard"
) :=
CWE.LinkExamples.windows_hard_link

theorem link_windows_shortcut : (
open CWE CWE.LinkExamples in WindowsShortcutFollowing (unguarded .windows) "shortcut.lnk"
) :=
CWE.LinkExamples.windows_shortcut

theorem link_junction_open : (
open CWE CWE.LinkExamples in JunctionMountPointOperation (unguarded .windows) "junction"
) :=
CWE.LinkExamples.junction_operation

theorem link_mount_open : (
open CWE CWE.LinkExamples in JunctionMountPointOperation (unguarded .windows) "mount"
) :=
CWE.LinkExamples.mount_point_operation

theorem link_intermediate_hard : (
open CWE CWE.LinkExamples in UnixHardLinkAccess (unguarded .unix) "chain"
) :=
CWE.LinkExamples.intermediate_hard_link

theorem link_no_symbolic_still_hard : (
open CWE CWE.LinkExamples in UnixHardLinkAccess (unguarded .unix noSymbolic) "hard"
) :=
CWE.LinkExamples.no_symbolic_switch_misses_hard_link

theorem link_no_following_still_hard : (
open CWE CWE.LinkExamples in WindowsHardLinkAccess (unguarded .windows noFollowing) "hard"
) :=
CWE.LinkExamples.no_following_still_has_hard_link

theorem link_failed_still_attempted : (
open CWE CWE.LinkExamples in ImproperLinkResolution (unguarded .unix allLinks false) "symbolic"
) :=
CWE.LinkExamples.failed_os_access_still_attempted

theorem link_failed_not_used : (
open CWE CWE.LinkExamples in ¬ IncorrectlyResolvedReference (unguarded .unix allLinks false).reference "symbolic"
) :=
CWE.LinkExamples.failed_os_access_is_not_used

theorem link_unix_not_windows : (
open CWE CWE.LinkExamples in ¬ WindowsHardLinkAccess (unguarded .unix) "hard"
) :=
CWE.LinkExamples.unix_is_not_windows

theorem link_symbolic_not_hard : (
open CWE CWE.LinkExamples in ¬ UnixHardLinkAccess (unguarded .unix) "symbolic"
) :=
CWE.LinkExamples.symbolic_is_not_hard

theorem link_hard_not_shortcut : (
open CWE CWE.LinkExamples in ¬ WindowsShortcutFollowing (unguarded .windows) "hard"
) :=
CWE.LinkExamples.hard_is_not_shortcut

theorem link_ordinary_lnk_not_link : (
open CWE CWE.LinkExamples in ¬ ImproperLinkResolution (unguarded .windows) "ordinary.lnk"
) :=
CWE.LinkExamples.ordinary_lnk_is_not_link

theorem link_ordinary_lnk_unintended : (
open CWE CWE.LinkExamples in IncorrectlyResolvedReference (unguarded .windows).reference "ordinary.lnk"
) :=
CWE.LinkExamples.ordinary_lnk_can_still_be_unintended

theorem link_shortcut_api_refuses : (
open CWE CWE.LinkExamples in ¬ WindowsShortcutFollowing (unguarded .windows noShortcuts) "shortcut.lnk"
) :=
CWE.LinkExamples.shortcut_api_may_refuse_following

theorem link_cycle_unresolved : (
open CWE CWE.LinkExamples in ¬ ImproperLinkResolution (unguarded .unix) "cycle"
) :=
CWE.LinkExamples.cycle_is_unresolved

theorem link_dangling_unresolved : (
open CWE CWE.LinkExamples in ¬ ImproperLinkResolution (unguarded .unix) "dangling"
) :=
CWE.LinkExamples.dangling_is_unresolved

theorem link_guarded_all_links : (
open CWE CWE.LinkExamples in ∀ platform follows completed request, ¬ ImproperLinkResolution (guarded platform follows completed) request
) :=
CWE.LinkExamples.guarded_all_links_safe

theorem link_guarded_all_forms : (
open CWE CWE.LinkExamples in ∀ platform follows completed request, ¬ UnixHardLinkAccess (guarded platform follows completed) request ∧ ¬ WindowsHardLinkAccess (guarded platform follows completed) request ∧ ¬ WindowsShortcutFollowing (guarded platform follows completed) request ∧ ¬ JunctionMountPointOperation (guarded platform follows completed) request
) :=
CWE.LinkExamples.guarded_all_forms_safe

theorem link_confined_target : (
open CWE CWE.LinkExamples in ¬ ImproperLinkResolution (unguarded .unix) "safe-link"
) :=
CWE.LinkExamples.confined_link_has_no_defect

theorem link_same_resource_guard : (
open CWE CWE.LinkExamples in select allowed (some ⟨1, [("hard", 1)]⟩) = none
) :=
CWE.LinkExamples.checked_resource_cannot_be_substituted

theorem link_no_attempt_no_defect : (
open CWE CWE.LinkExamples in ¬ ImproperLinkResolution (model .windows allLinks (fun _ => false) true) "hard"
) :=
CWE.LinkExamples.no_attempt_means_no_link_defect

theorem link_failed_junction_not_opened : (
open CWE CWE.LinkExamples in ¬ JunctionMountPointOperation (unguarded .windows allLinks false) "junction"
) :=
CWE.LinkExamples.failed_junction_is_not_opened

theorem case_1386_hard_link_without_junction : (
open CWE CWE.LinkExamples in WindowsHardLinkAccess (unguarded .windows) "hard" ∧ ¬ JunctionMountPointOperation (unguarded .windows) "hard"
) :=
open CWE CWE.LinkExamples in by
  refine ⟨windows_hard_link, ?_⟩
  apply trace_excludes_failure (result := ⟨1, [("hard", 1)]⟩) rfl
  intro step member
  simp only [List.mem_singleton] at member
  cases member
  decide

theorem case_1386_to_59 : (
open CWE in ∀ {R N T L : Type} {m : LinkAccess R N T L} {r : R}, JunctionMountPointOperation m r → ImproperLinkResolution m r
) :=
CWE.junctionMountPoint_implies_improperLinkResolution

theorem case_59_to_706_refinement : (
open CWE in ∀ {Request Name Resource Link : Type} {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : ImproperLinkResolution m request)
    (used : ∀ name target, m.attempts request name target → m.reference.uses request name target),
  IncorrectlyResolvedReference m.reference request
) :=
@CWE.usedImproperLinkResolution_implies_incorrectResolution

theorem case_62_to_59_refinement : (
open CWE in ∀ {Request Name Resource Link : Type} {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : UnixHardLinkAccess m request),
  ImproperLinkResolution m request
) :=
@CWE.unixHardLink_implies_improperLinkResolution

theorem case_64_to_59_refinement : (
open CWE in ∀ {Request Name Resource Link : Type} {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : WindowsShortcutFollowing m request),
  ImproperLinkResolution m request
) :=
@CWE.windowsShortcut_implies_improperLinkResolution

theorem case_65_to_59_refinement : (
open CWE in ∀ {Request Name Resource Link : Type} {m : LinkAccess Request Name Resource Link} {request : Request}
    (h : WindowsHardLinkAccess m request),
  ImproperLinkResolution m request
) :=
@CWE.windowsHardLink_implies_improperLinkResolution

end VulnologyTests.Proofs.LinkAccess
