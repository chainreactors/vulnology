import VulnologyTests.Assert
import Vulnology.Mod.LinkAccess

namespace VulnologyTests.Rejections.LinkAccess

-- link-unix-as-windows-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in WindowsHardLinkAccess (unguarded .unix) "hard"
) :=
CWE.LinkExamples.windows_hard_link

-- link-symbolic-as-hard-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in UnixHardLinkAccess (unguarded .unix) "symbolic"
) :=
CWE.LinkExamples.unix_hard_link

-- link-hard-as-shortcut-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in WindowsShortcutFollowing (unguarded .windows) "hard"
) :=
CWE.LinkExamples.windows_shortcut

-- link-lnk-suffix-as-link-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in WindowsShortcutFollowing (unguarded .windows) "ordinary.lnk"
) :=
CWE.LinkExamples.windows_shortcut

-- link-all-no-following-safe-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in ¬ WindowsHardLinkAccess (unguarded .windows noFollowing) "hard"
) :=
(CWE.LinkExamples.guarded_all_forms_safe .windows CWE.LinkExamples.noFollowing true "hard").2.1

-- link-failed-operation-used-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in IncorrectlyResolvedReference (unguarded .unix allLinks false).reference "symbolic"
) :=
CWE.LinkExamples.ordinary_lnk_can_still_be_unintended

-- link-failed-junction-opened-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in JunctionMountPointOperation (unguarded .windows allLinks false) "junction"
) :=
CWE.LinkExamples.junction_operation

-- link-guarded-hard-escape-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in UnixHardLinkAccess (guarded .unix) "hard"
) :=
CWE.LinkExamples.unix_hard_link

-- link-confined-target-escape-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in ImproperLinkResolution (unguarded .unix) "safe-link"
) :=
CWE.LinkExamples.failed_os_access_still_attempted

-- link-wrong-trace-link-overclaim
expect_proof_error
example : (
open CWE CWE.LinkExamples in CWE.LinkSnapshot.resolve snapshot allLinks 8 "symbolic" = some ⟨1, [("symbolic", 1)]⟩
) :=
by rfl

end VulnologyTests.Rejections.LinkAccess
