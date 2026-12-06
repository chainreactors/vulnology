import Vulnology.Mod.InputListProtection

namespace VulnologyTests.Proofs.InputListProtection

theorem list_permissive_allow : (
open CWE CWE.ListProtectionExamples in PermissiveAllowlist permissive 10
) :=
CWE.ListProtectionExamples.unsafe_explicitly_allowed

theorem list_incomplete_deny : (
open CWE CWE.ListProtectionExamples in IncompleteDenylist incomplete 10
) :=
CWE.ListProtectionExamples.unsafe_input_omitted

theorem list_permissive_validation : (
open CWE CWE.ListProtectionExamples in ImproperInputValidation permissive.validation 10
) :=
CWE.ListProtectionExamples.permissive_actual_acceptance

theorem list_incomplete_validation : (
open CWE CWE.ListProtectionExamples in ImproperInputValidation incomplete.validation 10
) :=
CWE.ListProtectionExamples.incomplete_actual_acceptance

theorem list_allowed_safe : (
open CWE CWE.ListProtectionExamples in ¬ PermissiveAllowlist permissive 1
) :=
CWE.ListProtectionExamples.safe_allowed_input_is_not_a_defect

theorem list_unlisted_safe : (
open CWE CWE.ListProtectionExamples in ¬ IncompleteDenylist incomplete 1
) :=
CWE.ListProtectionExamples.safe_unlisted_input_is_not_a_defect

theorem list_denied_not_allowed : (
open CWE CWE.ListProtectionExamples in ¬ PermissiveAllowlist incomplete 0
) :=
CWE.ListProtectionExamples.dangerous_denied_entry_is_not_allowlisted

theorem list_allow_not_deny : (
open CWE CWE.ListProtectionExamples in ¬ IncompleteDenylist permissive 20
) :=
CWE.ListProtectionExamples.unlisted_allow_input_is_not_denylist_omission

theorem list_unrelated_policy : (
open CWE CWE.ListProtectionExamples in ¬ PermissiveAllowlist notRelied 10
) :=
CWE.ListProtectionExamples.unrelated_list_is_not_protection

theorem list_sound_all_inputs : (
open CWE CWE.ListProtectionExamples in ∀ entries, (∀ entry, entry ∈ entries → safe entry) → ∀ input, ¬ PermissiveAllowlist (policy .allow entries (allowCheck entries)) input
) :=
CWE.ListProtectionExamples.sound_allowlist_excludes_defect

theorem list_complete_all_inputs : (
open CWE CWE.ListProtectionExamples in ∀ input, ¬ IncompleteDenylist resolvedDeny input
) :=
CWE.ListProtectionExamples.complete_projected_denylist_excludes_defect

theorem list_compensated_allow : (
open CWE CWE.ListProtectionExamples in PermissiveAllowlist guardedAllow 10 ∧ ¬ ImproperInputValidation guardedAllow.validation 10
) :=
CWE.ListProtectionExamples.independent_guard_compensates_for_allowlist

theorem list_compensated_deny : (
open CWE CWE.ListProtectionExamples in IncompleteDenylist guardedDeny 10 ∧ ¬ ImproperInputValidation guardedDeny.validation 10
) :=
CWE.ListProtectionExamples.independent_guard_compensates_for_denylist

end VulnologyTests.Proofs.InputListProtection
