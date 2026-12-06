import VulnologyTests.Assert
import VulnologyExamples.SessionExamples

namespace VulnologyTests.Rejections.SessionExamples

-- session-bounded-config-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionExamples in InsufficientSessionTimeout (timeoutModel login started original) false 21
) :=
CWE.SessionExamples.excessive_inactivity

-- session-safe-runtime-invalid-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionExamples in ImproperSessionInvalidation (invalidationModel login started original started original idle handle) false true 21
) :=
CWE.SessionExamples.ignored_idle_expiration

-- session-inactive-flag-safety-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionExamples in NoReadmission ignoreActive { started with current := some { original with active := false } } 21
) :=
CWE.SessionExamples.inactive_flag_cannot_authorize_effect

-- session-safe-management-defect-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionExamples in ImproperSessionManagement (managementModel login started original establish handle) false
) :=
CWE.SessionExamples.bad_runtime_is_management_defect

-- session-unknown-is-safe-snapshot-overclaim
expect_proof_error
example : (
open CWE CWE.SessionProtocol CWE.SessionExamples in interpretObserved 21 none = .ok started
) :=
by rfl

end VulnologyTests.Rejections.SessionExamples
