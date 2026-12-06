import VulnologyTests.Assert
import Vulnology.CWE.AccessControl

namespace VulnologyTests.Rejections.AccessControl

-- missing-requires-check
expect_proof_error
example : (
open CWE CWE.Examples in IncorrectAuthorization failClosed 1
) :=
by exact ⟨⟨trivial, trivial⟩, true, rfl, by decide⟩

-- immutable-key-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in UserControlledKeyBypass immutableKey 11
) :=
CWE.Examples.controlled_key_bypass

-- delegated-key-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in UserControlledKeyBypass delegatedKey 11
) :=
CWE.Examples.controlled_key_bypass

-- denied-key-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in UserControlledKeyBypass deniedKey 11
) :=
CWE.Examples.controlled_key_bypass

-- wrong-target-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in UserControlledKeyBypass keyLookup 12
) :=
CWE.Examples.controlled_key_bypass

-- public-resource-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in MissingAuthorization public 1
) :=
CWE.Examples.missing_check

-- no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in ExploitedAccessControl bypassed (fun _ => False) 1
) :=
by exact ⟨trivial, trivial, by decide, trivial⟩

-- fail-closed-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in ImproperAccessControl failClosed.access 1
) :=
CWE.Examples.enforcement_failure

-- contained-tracking-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in ImproperPrivilegeManagement containedPrivilegeError 0
) :=
CWE.Examples.privilege_management_failure .track

-- check-is-correct-overclaim
expect_proof_error
example : (
open CWE CWE.Examples in IncorrectAuthorization correct 1
) :=
CWE.Examples.incorrect_allowance

-- global-sibling-exclusion
expect_proof_error
example : (
open CWE CWE.Examples in ¬ (ImproperPrivilegeManagement (privilegeStep .check) 0 ∧ UserControlledKeyBypass keyLookup 11)
) :=
by intro h; exact CWE.missing_and_incorrect_exclusive_at_same_check h.1 h.2

-- all-access-is-authz
expect_proof_error
example : (
open CWE CWE.Examples in ImproperAuthorization correct 1
) :=
CWE.Examples.enforcement_failure

-- wrong-resource-context-overclaim
expect_proof_error
example : (
open CWE.KeyLookup.Examples in wrongResource.context revoked 0 1 1 = ⟨revoked, 0, 1⟩
) :=
by rfl

-- wrong-actor-context-overclaim
expect_proof_error
example : (
open CWE.KeyLookup.Examples in wrongActor.context revoked 0 1 1 = ⟨revoked, 0, 1⟩
) :=
by rfl

-- stale-cache-safety-overclaim
expect_proof_error
example : (
open CWE.KeyLookup.Examples in revoked 0 1 = true
) :=
CWE.KeyLookup.Examples.cached_safe_if_grants_preserved CWE.KeyLookup.Examples.delegated CWE.KeyLookup.Examples.revoked (by intro actor resource grant; exact grant) 0 1 1 (by decide)

-- performed-denial-missing-overclaim
expect_proof_error
example : (
open CWE CWE.KeyLookup.Examples in MissingAuthorization (authorization ignoresDenial revoked 0 1) 1
) :=
by exact ⟨⟨trivial, rfl⟩, rfl⟩

-- missing-closed-correct-overclaim
expect_proof_error
example : (
open CWE CWE.KeyLookup.Examples in ¬ ImproperAuthorization (authorization missingClosed revoked 0 1) 1
) :=
by apply CWE.correctAuthorization_excludes_improperAuthorization; exact ⟨false, rfl, by decide⟩

-- missing-key-delivery-overclaim
expect_proof_error
example : (
open CWE.KeyLookup.Examples in absentKey.run revoked 0 1 = some 1
) :=
by decide

-- ignored-denial-safe-overclaim
expect_proof_error
example : (
open CWE CWE.KeyLookup.Examples in ¬ EnforcementFailure (control ignoresDenial revoked 0 1) 1
) :=
by decide

end VulnologyTests.Rejections.AccessControl
