import VulnologyTests.Assert
import Vulnology.Mod.PrivilegeContextSwitch

namespace VulnologyTests.Rejections.PrivilegeContextSwitch

-- privilege-context-stale-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeContextExamples in ¬ PrivilegeContextSwitchError (switching stale) lateral
) :=
CWE.PrivilegeContextExamples.repaired_excludes_switch_error _

-- privilege-context-transient-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeContextExamples in ¬ PrivilegeContextSwitchError (switching transient) lateral
) :=
CWE.PrivilegeContextExamples.repaired_excludes_switch_error _

-- privilege-context-final-only-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PrivilegeContextExamples in ¬ PrivilegeContextSwitchError (switching transient) lateral
) :=
CWE.PrivilegeContextExamples.final_only_misses_transient

end VulnologyTests.Rejections.PrivilegeContextSwitch
