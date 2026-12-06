import VulnologyTests.Assert
import VulnologyExamples.EntityBehaviorExamples

namespace VulnologyTests.Rejections.EntityBehaviorExamples

-- entity-behavior-cross-platform-head-always-safe
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in ¬ RelianceOnUnguaranteedBehavior (relianceModel (.use (.api .enumerate) .head) portable request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in pinned_758_excluded _ _

-- entity-behavior-lucky-input-removes-reliance
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in ¬ RelianceOnUnguaranteedBehavior (relianceModel (.use (.api .enumerate) .head) portable equalRequest) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in pinned_758_excluded _ _

-- entity-behavior-sorted-inconsistent-implies-reliance
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in RelianceOnUnguaranteedBehavior (relianceModel (.use (.api .enumerate) .sorted) portable request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_758

-- entity-behavior-platform-names-alone-prove-inconsistency
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in UseOfFunctionWithInconsistentImplementations (evolutionModel (.use (.api .enumerate) .head) pinned request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_474

-- entity-behavior-same-contract-platforms-are-inconsistent
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in UseOfFunctionWithInconsistentImplementations (evolutionModel (.use (.api .enumerate) .head) { pinned with deployments := [.oldVersion, .newVersion] } request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_474

-- entity-behavior-legacy-name-proves-deprecation
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in UseOfObsoleteFunction (evolutionModel (.use (.api .legacy) .head) portable request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_477

-- entity-behavior-obsolete-implies-unguaranteed
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in RelianceOnUnguaranteedBehavior (relianceModel (.use (.api .legacy) .head) obsoleteVersion request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_758

-- entity-behavior-unknown-platform-is-known-missing
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in run (.use (.api .enumerate) .head) (some { portable with specifications := fun _ _ => none }) request = .error .unavailableFunction
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in by decide

-- entity-behavior-unknown-guarantee-is-false
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in run (.use (.api .enumerate) .head) (some { pinned with minimumGuaranteed := fun _ => none }) request = .used (receipt (.api .enumerate) .head)
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in by decide

-- entity-behavior-constant-is-a-real-use
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in RelianceOnUnguaranteedBehavior (relianceModel (.constant 2) portable request) ()
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in actual_758

-- entity-behavior-unknown-input-zero
expect_proof_error
example : (
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in run (.use (.api .enumerate) .head) (some pinned) { request with first := none } = .used (receipt (.api .enumerate) .head)
) :=
open CWE CWE.EntityBehaviorProtocol CWE.EntityBehaviorExamples in by decide

end VulnologyTests.Rejections.EntityBehaviorExamples
