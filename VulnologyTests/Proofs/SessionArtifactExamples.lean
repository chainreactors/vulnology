import VulnologyExamples.SessionArtifactExamples

namespace VulnologyTests.Proofs.SessionArtifactExamples

theorem case_1467_shared_complete_result : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (.shared (some shared)) inventory = .completed sharedOutputs
) :=
CWE.SessionArtifactExamples.shared_complete_result

theorem case_1467_individual_complete_result : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate .perSession inventory = .completed individualOutputs
) :=
CWE.SessionArtifactExamples.individual_complete_result

theorem case_1467_shared_is_1467 : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in SingularAuthenticationArtifactForMultipleSessions (view (evaluate (.shared (some shared)) inventory))
) :=
CWE.SessionArtifactExamples.shared_is_1467

theorem case_1467_shared_cross_application_is_1467 : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in SingularAuthenticationArtifactForMultipleSessions (view (evaluate (.shared (some shared)) inventory)) ∧
      first.1 ≠ third.1 ∧ first.2 = third.2
) :=
CWE.SessionArtifactExamples.shared_cross_application_is_1467

theorem case_1467_individual_no_1467 : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ¬ SingularAuthenticationArtifactForMultipleSessions (view (evaluate .perSession inventory))
) :=
CWE.SessionArtifactExamples.individual_no_1467

theorem case_1467_pair_collision_is_not_universal : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in Bound (.completed mixedOutputs) first shared ∧ Bound (.completed mixedOutputs) second shared ∧
      ¬ (view (.completed mixedOutputs)).Shared shared
) :=
CWE.SessionArtifactExamples.pair_collision_is_not_universal

theorem case_1467_mixed_no_1467 : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed mixedOutputs))
) :=
CWE.SessionArtifactExamples.mixed_no_1467

theorem case_1467_one_session_is_not_multiple : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed [issued first shared]))
) :=
CWE.SessionArtifactExamples.one_session_is_not_multiple

theorem case_1467_empty_scope_is_not_multiple : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed []))
) :=
CWE.SessionArtifactExamples.empty_scope_is_not_multiple

theorem case_1467_shared_accesses_two_sessions : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in (operate (issued first shared) (some shared) 1).core.protectedValue = 1 ∧
    (operate (issued third shared) (some shared) 1).core.protectedValue = 1
) :=
CWE.SessionArtifactExamples.shared_accesses_two_sessions

theorem case_1467_known_empty_inventory : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (Selection.perSession (Artifact := Artifact)) (some []) = .completed []
) :=
CWE.SessionArtifactExamples.known_empty_inventory

theorem case_1467_duplicate_session_rejected : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (.shared (some shared)) (some [creation first, creation first]) =
      .rejected (.duplicateSession first) (some [creation first, creation first])
) :=
CWE.SessionArtifactExamples.duplicate_session_rejected

theorem case_1467_reused_individual_artifact_rejected : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate .perSession (some [creation first, { creation second with candidate := (creation first).candidate }]) =
      .rejected (.reusedArtifact second)
        (some [creation first, { creation second with candidate := (creation first).candidate }])
) :=
CWE.SessionArtifactExamples.reused_individual_artifact_rejected

theorem case_1467_missing_shared_artifact_rejected : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (.shared none) inventory = .rejected (.missingArtifact first) inventory
) :=
CWE.SessionArtifactExamples.missing_shared_artifact_rejected

theorem case_1467_missing_individual_artifact_rejected : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate .perSession (some [{ creation first with candidate := (none : Option Artifact) }]) =
      .rejected (.missingArtifact first) (some [{ creation first with candidate := (none : Option Artifact) }])
) :=
CWE.SessionArtifactExamples.missing_individual_artifact_rejected

theorem case_1467_failed_authentication_retains_original_batch : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in evaluate (.shared (some shared)) (some [creation first, unauthenticated]) =
      .rejected (.sessionFailure second .authenticationRejected) (some [creation first, unauthenticated])
) :=
CWE.SessionArtifactExamples.failed_authentication_retains_original_batch

theorem case_1467_unknown_inventory_is_retained : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ∀ (selection : Selection Artifact) history, execute selection 10 none history =
      (.rejected .unknownInventory none, history ++ [⟨10, .rejected .unknownInventory⟩])
) :=
CWE.SessionArtifactExamples.unknown_inventory_is_retained

theorem case_1467_wrong_artifact_has_no_effect : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ∀ history, access 12 (issued first shared) (some ⟨authority, 0⟩) 1 history =
      (⟨(issued first shared).core, .error .wrongArtifact⟩, history ++ [⟨12, .error .wrongArtifact⟩])
) :=
CWE.SessionArtifactExamples.wrong_artifact_has_no_effect

theorem case_1467_missing_presented_artifact_is_logged : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ∀ history, access 12 (issued first shared) none 1 history =
      (⟨(issued first shared).core, .error .missingArtifact⟩, history ++ [⟨12, .error .missingArtifact⟩])
) :=
CWE.SessionArtifactExamples.missing_presented_artifact_is_logged

theorem case_1467_same_bytes_different_authority_rejected : (
open CWE CWE.SessionArtifactRuntime CWE.SessionArtifactInterpretation CWE.SessionArtifactExamples in ∀ history, access 12 (issued first shared) (some ⟨⟨12, 17⟩, shared.value⟩) 1 history =
      (⟨(issued first shared).core, .error .wrongArtifact⟩, history ++ [⟨12, .error .wrongArtifact⟩])
) :=
CWE.SessionArtifactExamples.same_bytes_different_authority_rejected

theorem case_1467_issued_session_ownership_alone_permits_shared_artifact : (
open CWE CWE.SessionArtifactExamples CWE.SessionArtifactRuntime in
  let assignments := view (evaluate (.shared (some shared)) inventory)
  let manager : SessionManagement Key Key Nat (Option AuthenticationProtocol.Credential) Nat Nat Unit Key :=
    ⟨assignments.lifecycle, assignments.inScope, (),
     fun _ k _ => assignments.Authenticated k ∧ assignments.provided k k shared ∧ assignments.bound k shared,
     fun _ k _ => assignments.Authenticated k, some⟩
  SingularAuthenticationArtifactForMultipleSessions assignments ∧
    manager.Reaches first () first () ∧ ¬ ImproperSessionManagement manager first
) :=
open CWE CWE.SessionArtifactExamples in by
  have one := scoped_authenticated _ first shared sharedOutputs shared_complete_result (by simp [sharedOutputs])
  have delivery := CWE.SessionArtifactInterpretation.shared_artifact_covers_complete_output
    (lifecycle (CWE.SessionArtifactRuntime.evaluate (.shared (some shared)) inventory)) inventory shared
    (fun _ _ _ actual => actual.1.1) first first 7 one.1
    (authenticated _ first shared sharedOutputs shared_complete_result (by simp [sharedOutputs]))
  exact ⟨shared_is_1467, ⟨⟨[], .nil _⟩, rfl, one, delivery⟩,
    compliantTransitions_exclude_improperSessionManagement (fun _ _ _ actual => actual.1)⟩

end VulnologyTests.Proofs.SessionArtifactExamples
