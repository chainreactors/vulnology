import Vulnology.CWE.SessionArtifactInterpretation
import VulnologyExamples.SessionExamples
import Vulnology.CWE.SessionIdentifierProtocol

namespace CWE.SessionArtifactExamples

open SessionArtifactRuntime SessionArtifactInterpretation

abbrev Artifact := SessionIdentifierProtocol.Identifier
abbrev authority : SessionIdentifierProtocol.Authority := ⟨11, 17⟩
abbrev shared : Artifact := ⟨authority, 9001⟩
abbrev first : Key := (0, 21)
abbrev second : Key := (0, 22)
abbrev third : Key := (1, 21)

/-- A total fixture family of legitimate logins by account 7. The scope below
contains only the actual completed batch, not every syntactically possible key. -/
abbrev creation (key : Key) : Creation Artifact :=
  ⟨key.1, { SessionExamples.login with session := key.2 }, some ⟨authority, key.1 * 1000 + key.2⟩⟩

abbrev issued (key : Key) (artifact : Artifact) : Issued Artifact :=
  ⟨creation key, artifact, SessionProtocol.establish SessionProtocol.initial (creation key).login⟩

abbrev inventory : Option (List (Creation Artifact)) := some [creation first, creation second, creation third]
abbrev sharedOutputs := [issued first shared, issued second shared, issued third shared]
abbrev individualOutputs := [issued first ⟨authority, 21⟩, issued second ⟨authority, 22⟩, issued third ⟨authority, 1021⟩]
abbrev mixedOutputs := [issued first shared, issued second shared, issued third ⟨authority, 1021⟩]

abbrev lifecycle (result : Result Artifact) :
    SessionLifecycle Key Key Nat (Option AuthenticationProtocol.Credential) Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  authentication := (AuthenticationExecutionExamples.execution AuthenticationEntryProtocol.repaired).onOccurrences
    (fun key => (creation key).login.attempt)
  moment := fun key => (creation key).login.moment
  created := fun occurrence key => occurrence = key ∧ ∃ outputs,
    result = .completed outputs ∧ ∃ row ∈ outputs,
    row.creation = creation key ∧
    row.core = SessionProtocol.establish SessionProtocol.initial (creation key).login ∧
    row.core.current = some { SessionExamples.original with id := key.2 }
  owner := fun _ => 7
  userRelated := fun _ => True

abbrev view (result : Result Artifact) := model (lifecycle result) result

theorem authenticated (result key artifact outputs)
    (completed : result = .completed outputs) (present : issued key artifact ∈ outputs) :
    (lifecycle result).AuthenticatedSession key key 7 := by
  refine ⟨⟨rfl, outputs, completed, issued key artifact, present, rfl, rfl, rfl⟩, rfl, ?_, rfl, ?_, rfl⟩
  · exact ⟨⟨trivial, trivial, Or.inl rfl⟩, rfl, 7, rfl,
      ⟨rfl, Or.inr ⟨⟨11, 7, 13, true⟩, rfl, by simp [creation, SessionExamples.login]⟩⟩, rfl⟩
  · exact ⟨7, rfl, ⟨11, 7, 13, true⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem scoped_authenticated (result key artifact outputs)
    (completed : result = .completed outputs) (present : issued key artifact ∈ outputs) :
    (view result).Authenticated key :=
  ⟨⟨artifact, outputs, completed, issued key artifact, present, rfl, rfl⟩,
    key, 7, authenticated result key artifact outputs completed present⟩

theorem shared_complete_result : evaluate (.shared (some shared)) inventory = .completed sharedOutputs := rfl
theorem individual_complete_result : evaluate .perSession inventory = .completed individualOutputs := rfl

theorem shared_is_1467 :
    SingularAuthenticationArtifactForMultipleSessions (view (evaluate (.shared (some shared)) inventory)) := by
  refine ⟨shared, first, second, by decide, ?_, ?_, ?_⟩
  · exact scoped_authenticated _ first shared sharedOutputs shared_complete_result (by simp [sharedOutputs])
  · exact scoped_authenticated _ second shared sharedOutputs shared_complete_result (by simp [sharedOutputs])
  · exact shared_artifact_covers_complete_output _ inventory shared (fun _ _ _ actual => actual.1.1)

theorem shared_cross_application_is_1467 :
    SingularAuthenticationArtifactForMultipleSessions (view (evaluate (.shared (some shared)) inventory)) ∧
      first.1 ≠ third.1 ∧ first.2 = third.2 := by
  refine ⟨?_, by decide, rfl⟩
  refine ⟨shared, first, third, by decide, ?_, ?_, ?_⟩
  · exact scoped_authenticated _ first shared sharedOutputs shared_complete_result (by simp [sharedOutputs])
  · exact scoped_authenticated _ third shared sharedOutputs shared_complete_result (by simp [sharedOutputs])
  · exact shared_artifact_covers_complete_output _ inventory shared (fun _ _ _ actual => actual.1.1)

theorem individual_no_1467 :
    ¬ SingularAuthenticationArtifactForMultipleSessions (view (evaluate .perSession inventory)) :=
  per_session_excludes_1467 _ _

theorem pair_collision_is_not_universal :
    Bound (.completed mixedOutputs) first shared ∧ Bound (.completed mixedOutputs) second shared ∧
      ¬ (view (.completed mixedOutputs)).Shared shared := by
  refine ⟨⟨mixedOutputs, rfl, issued first shared, by simp [mixedOutputs], rfl, rfl⟩,
    ⟨mixedOutputs, rfl, issued second shared, by simp [mixedOutputs], rfl, rfl⟩, ?_⟩
  apply absentSessionBinding_excludes_sharedArtifact
    (scoped_authenticated _ third ⟨authority, 1021⟩ mixedOutputs rfl (by simp [mixedOutputs]))
  simp [Bound, mixedOutputs, issued, creation, Creation.key, first, second, third, shared]

theorem mixed_no_1467 : ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed mixedOutputs)) := by
  rintro ⟨artifact, _, _, _, _, _, all⟩
  have one := (all first first 7
    (scoped_authenticated _ first shared mixedOutputs rfl (by simp [mixedOutputs])).1
    (authenticated _ first shared mixedOutputs rfl (by simp [mixedOutputs]))).2
  have same : artifact = shared := by
    have value : shared = artifact := by
      simpa [Bound, mixedOutputs, issued, creation, Creation.key, first, second, third, shared] using one
    exact value.symm
  subst artifact
  exact pair_collision_is_not_universal.2.2 all

theorem one_session_is_not_multiple :
    ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed [issued first shared])) := by
  apply atMostOneAuthenticatedSession_excludes_singularArtifact
  rintro a b ⟨⟨_, outputs, completed, one, oneIn, aKey, _⟩, _⟩
    ⟨⟨_, others, otherCompleted, two, twoIn, bKey, _⟩, _⟩
  cases completed
  cases otherCompleted
  have oneEq : one = issued first shared := List.mem_singleton.mp oneIn
  have twoEq : two = issued first shared := List.mem_singleton.mp twoIn
  subst one
  subst two
  exact aKey.symm.trans bKey

theorem empty_scope_is_not_multiple :
    ¬ SingularAuthenticationArtifactForMultipleSessions (view (.completed [])) := by
  apply atMostOneAuthenticatedSession_excludes_singularArtifact
  rintro a b ⟨⟨_, outputs, completed, one, present, _⟩, _⟩ _
  cases completed
  cases present

theorem shared_accesses_two_sessions :
    (operate (issued first shared) (some shared) 1).core.protectedValue = 1 ∧
    (operate (issued third shared) (some shared) 1).core.protectedValue = 1 := ⟨rfl, rfl⟩

theorem unknown_inventory_is_retained (selection : Selection Artifact) (history) :
    execute selection 10 none history =
      (.rejected .unknownInventory none, history ++ [⟨10, .rejected .unknownInventory⟩]) := rfl

theorem known_empty_inventory : evaluate (Selection.perSession (Artifact := Artifact)) (some []) = .completed [] := rfl

theorem duplicate_session_rejected :
    evaluate (.shared (some shared)) (some [creation first, creation first]) =
      .rejected (.duplicateSession first) (some [creation first, creation first]) := rfl

theorem reused_individual_artifact_rejected :
    evaluate .perSession (some [creation first, { creation second with candidate := (creation first).candidate }]) =
      .rejected (.reusedArtifact second)
        (some [creation first, { creation second with candidate := (creation first).candidate }]) := rfl

theorem missing_shared_artifact_rejected :
    evaluate (.shared none) inventory = .rejected (.missingArtifact first) inventory := rfl

theorem missing_individual_artifact_rejected :
    evaluate .perSession (some [{ creation first with candidate := (none : Option Artifact) }]) =
      .rejected (.missingArtifact first) (some [{ creation first with candidate := (none : Option Artifact) }]) := rfl

abbrev unauthenticated : Creation Artifact :=
  { creation second with login := { (creation second).login with attempt := AuthenticationExecutionExamples.missing } }

theorem failed_authentication_retains_original_batch :
    evaluate (.shared (some shared)) (some [creation first, unauthenticated]) =
      .rejected (.sessionFailure second .authenticationRejected) (some [creation first, unauthenticated]) := rfl

theorem wrong_artifact_has_no_effect (history) :
    access 12 (issued first shared) (some ⟨authority, 0⟩) 1 history =
      (⟨(issued first shared).core, .error .wrongArtifact⟩, history ++ [⟨12, .error .wrongArtifact⟩]) := rfl

theorem missing_presented_artifact_is_logged (history) :
    access 12 (issued first shared) none 1 history =
      (⟨(issued first shared).core, .error .missingArtifact⟩, history ++ [⟨12, .error .missingArtifact⟩]) := rfl

theorem same_bytes_different_authority_rejected (history) :
    access 12 (issued first shared) (some ⟨⟨12, 17⟩, shared.value⟩) 1 history =
      (⟨(issued first shared).core, .error .wrongArtifact⟩, history ++ [⟨12, .error .wrongArtifact⟩]) := rfl

end CWE.SessionArtifactExamples
