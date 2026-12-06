import Vulnology.Mod.QueryInformationRuntime

namespace CWE.QueryInformationExamples
open QueryInformationRuntime

private instance exceptDecidableEq [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A)
  | .error left,.error right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .ok left,.ok right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .error _,.ok _ => isFalse (by intro same; cases same)
  | .ok _,.error _ => isFalse (by intro same; cases same)

def privateDocument (salary : Nat) : Document := ⟨1,false,[(0,salary),(1,95)],.append (.append (.literal 11) (.field 0)) (.literal 6),.project 1 10⟩
def publicDocument : Document := ⟨2,true,[(0,2)],.append (.literal 10) (.field 0),.literal 3⟩
def otherDocument (salary : Nat) : Document := ⟨3,false,[(0,salary)],.append (.literal 12) (.field 0),.literal 3⟩
def world (salary other : Nat) : World := [(0,privateDocument salary),(1,publicDocument),(2,otherDocument other)]
def worlds : List World := [world 7 4,world 8 3,world 7 5,world 8 4]
def unique : Query := .statistics (.sum (.field 0)) (.tag 1)
def total : Query := .statistics (.sum (.field 0)) .all
def other : Query := .statistics (.sum (.field 0)) (.tag 3)
def count : Query := .statistics .count (.contains 7)
def queries : List Query := [.direct 0,.metadata 0,.search 11,.search 10,unique,total,other,count]
def environment : Environment := {
  world := world 7 4
  sensitivity := some ((List.range 20).map fun value => (value,value == 7 || value == 8 || value == 9))
  authorization := some ((List.range 20).map fun value => ((1,value),!(value == 7 || value == 8 || value == 9)))
  originalAccess := some [((1,0),false),((1,1),true),((1,2),false)]
  metadataAccess := some [((1,0),true),((1,1),true),((1,2),true)]
  indexAccess := some [(1,true)]
  queryAccess := some (queries.map fun query => ((1,query),true))
  candidates := some worlds
  target := some ⟨0,.field 0⟩ }
def request (input : Input) (read : Bool := true) : Request := ⟨1,some 1,some input,some read⟩
def workflow (program : Program) (inputs : List Input) (credits : Option Nat := some 20) : Machine :=
  run (evaluate program) (some environment) ((.build :: inputs).map request) (initial credits)
def inferred (program : Program) (queries : List Query) : Machine :=
  workflow program ((queries.map Input.query) ++ [.infer])
def firstKnowledge (state : Machine) : Knowledge :=
  (state.knowledge.head?).getD ⟨0,[],[],[],0⟩
def firstObservation (state : Machine) : Observation :=
  (state.observations.head?).getD ⟨⟨0,0,.direct 0,⟨[],[],false⟩,false⟩,[],false⟩

/-- Definitional fixtures use explicit constructors only for choosing a witness;
all produced/observed/derived/policy obligations are independently checked. -/
private instance verifiedDecidable (program environment state observed) :
    Decidable (verifiedObservation program environment state observed) := by unfold verifiedObservation; infer_instance
private instance knowledgeDecidable (program environment state knowledge) :
    Decidable (verifiedKnowledge program environment state knowledge) := by
  unfold verifiedKnowledge
  infer_instance
private instance knownDecidable (knowledge) : Decidable (Known knowledge) := by unfold Known; infer_instance
private instance uncertainDecidable (knowledge) : Decidable (Uncertain knowledge) := by unfold Uncertain; infer_instance

theorem actual_index_exposes_surrounding_sensitive_text :
    ImproperAuthorizationOfSensitiveIndex (indexModel raw environment (workflow raw [.query (.search 11)])) () := by
  let observed := firstObservation (workflow raw [.query (.search 11)])
  refine ⟨0,observed,7,1,?_,?_,?_,?_,?_⟩
  · change True ∧ verifiedObservation raw environment _ observed ∧ 7 ∈ observed.content ∧ sensitivity environment 7 = some true
    exact ⟨True.intro,by decide,by decide,by decide⟩
  · exact ⟨⟨0,privateDocument 7,[11,7,6],[9]⟩,11,by decide,by decide,by decide,rfl,by decide⟩
  · exact ⟨⟨0,privateDocument 7,[11,7,6],[9]⟩,by decide,by decide,Or.inr ⟨11,rfl,by decide⟩⟩
  · change original environment 1 0 = .ok false
    decide
  · exact ⟨rfl,by decide⟩

theorem actual_metadata_derivation_exposes_original_sensitive_fact :
    SensitiveInformationThroughMetadata (metadataModel raw environment (workflow raw [.query (.metadata 0)])) () := by
  let observed := firstObservation (workflow raw [.query (.metadata 0)])
  refine ⟨0,observed,9,1,?_,?_,?_,?_⟩
  · change True ∧ verifiedObservation raw environment _ observed ∧ 9 ∈ observed.content ∧ sensitivity environment 9 = some true
    exact ⟨True.intro,by decide,by decide,by decide⟩
  · exact ⟨⟨0,privateDocument 7,[11,7,6],[9]⟩,by decide,by decide,Or.inl ⟨rfl,by decide⟩⟩
  · change original environment 1 0 = .ok false
    decide
  · exact ⟨rfl,by decide⟩

theorem safe_index_and_metadata_enforce_original_acl :
    (workflow safe [.query (.search 11),.query (.metadata 0)]).failure = none ∧
    (workflow safe [.query (.search 11),.query (.metadata 0)]).readings =
      [(0,.obtained 0 1 []),(1,.denied)] ∧
    ¬ ImproperAuthorizationOfSensitiveIndex (indexModel safe environment (workflow safe [.query (.search 11),.query (.metadata 0)])) () ∧
    ¬ SensitiveInformationThroughMetadata (metadataModel safe environment (workflow safe [.query (.search 11),.query (.metadata 0)])) () := by
  refine ⟨by decide,by decide,?_⟩
  exact public_observations_exclude_612_1230 _ _ _ (by decide)

theorem directly_protected_does_not_imply_index_protected :
    (workflow raw [.query (.direct 0)]).readings = [(0,.denied)] ∧
    (workflow raw [.query (.search 11)]).readings = [(0,.obtained 0 1 [11,7,6])] ∧
    authorization environment 1 7 = some false := by decide

theorem unique_approved_query_gains_sensitive_knowledge :
    SensitiveInformationThroughDataQueries (inferenceModel raw environment (inferred raw [unique])) () := by
  let knowledge := firstKnowledge (inferred raw [unique])
  refine ⟨knowledge,7,1,?_,rfl,?_,?_,?_⟩
  · exact ⟨True.intro,by decide,rfl,by decide⟩
  · decide
  · exact ⟨(world 8 3,8),by decide,by decide⟩
  · decide

theorem genuine_multistage_differencing_infers_same_target :
    SensitiveInformationThroughDataQueries (inferenceModel raw environment (inferred raw [total,other])) () := by
  let knowledge := firstKnowledge (inferred raw [total,other])
  refine ⟨knowledge,7,1,?_,rfl,?_,?_,?_⟩
  · exact ⟨True.intro,by decide,rfl,by decide⟩
  · decide
  · exact ⟨(world 8 3,8),by decide,by decide⟩
  · decide

theorem targeted_count_infers_membership_without_identity_in_answer :
    SensitiveInformationThroughDataQueries (inferenceModel raw environment (inferred raw [count])) () := by
  let knowledge := firstKnowledge (inferred raw [count])
  refine ⟨knowledge,7,1,?_,rfl,?_,?_,?_⟩
  · exact ⟨True.intro,by decide,rfl,by decide⟩
  · decide
  · exact ⟨(world 8 3,8),by decide,by decide⟩
  · decide

theorem unique_query_does_not_return_target_identity :
    (workflow raw [.query unique]).readings = [(0,.obtained 0 1 [7])] ∧
    (workflow raw [.query count]).readings = [(0,.obtained 0 1 [1])] := by decide

theorem one_aggregate_reduces_worlds_without_learning_target :
    (firstKnowledge (inferred raw [total])).prior.length = 4 ∧
    (firstKnowledge (inferred raw [total])).posterior.length = 2 ∧
    ¬ Known (firstKnowledge (inferred raw [total])) := by decide

theorem either_differencing_query_alone_leaves_target_uncertain :
    ¬ Known (firstKnowledge (inferred raw [total])) ∧
    ¬ Known (firstKnowledge (inferred raw [other])) := by decide

theorem safe_statistics_remain_real_useful_public_aggregates :
    (inferred safe [total,other,unique,count]).failure = none ∧
    (inferred safe [total,other,unique,count]).readings =
      [(0,.obtained 0 1 [2]),(1,.obtained 1 1 [0]),(2,.obtained 2 1 [0]),(3,.obtained 3 1 [0])] ∧
    (firstKnowledge (inferred safe [total,other,unique,count])).posterior.length = 4 ∧
    ¬ Known (firstKnowledge (inferred safe [total,other,unique,count])) := by decide

theorem explicit_alignment_of_inference_and_protected_metadata :
    SensitiveInformationThroughMetadata (inferredMetadataModel raw environment (inferred raw [total,other])) () := by
  let knowledge := firstKnowledge (inferred raw [total,other])
  refine ⟨0,knowledge,7,1,?_,?_,?_,?_⟩
  · exact ⟨True.intro,by decide,rfl,by decide⟩
  · exact ⟨⟨0,.field 0⟩,rfl,rfl,by decide,rfl,by decide⟩
  · change original environment 1 0 = .ok false
    decide
  · exact ⟨rfl,rfl,by decide⟩


theorem safe_statistics_do_not_infer_confidential_fact :
    ¬ SensitiveInformationThroughDataQueries (inferenceModel safe environment (inferred safe [total,other,unique,count])) () := by
  intro learned
  rcases learned_requires_actual_prior_and_posterior _ _ _ learned with ⟨knowledge,⟨present,_⟩,_,known⟩
  have only : (inferred safe [total,other,unique,count]).knowledge =
      [firstKnowledge (inferred safe [total,other,unique,count])] := by decide
  rw [only] at present
  have same := List.mem_singleton.mp present
  subst knowledge
  exact safe_statistics_remain_real_useful_public_aggregates.2.2.2 known

theorem no_actual_read_never_creates_statistical_knowledge :
    (run (evaluate raw) (some environment)
      [request .build,request (.query unique) false,request .infer] (initial (some 20))).failure = some .noStatistics ∧
    (run (evaluate raw) (some environment)
      [request .build,request (.query unique) false,request .infer] (initial (some 20))).knowledge = [] := by decide

theorem already_known_prior_cannot_manufacture_information_gain :
    (inferData raw { environment with candidates := some [world 7 4] } 1
      (workflow raw [.query unique]).observations).toOption.map (fun knowledge =>
        knowledge.prior.any (fun candidate => candidate.2 != knowledge.fact)) = some false := by decide

theorem not_every_output_difference_is_statistical_inference :
    (workflow raw [.query (.search 11)]).knowledge = [] ∧
    ¬ SensitiveInformationThroughDataQueries (inferenceModel raw environment (workflow raw [.query (.search 11)])) () := by
  exact ⟨by decide,no_inference_excludes_202 _ _ _ (by decide)⟩

theorem private_search_and_metadata_have_independent_policies :
    (run (evaluate raw) (some { environment with indexAccess := some [(1,false)] })
      [request .build,request (.query (.search 11))] (initial (some 20))).readings = [(0,.denied)] ∧
    (run (evaluate raw) (some { environment with metadataAccess := some [((1,0),false)] })
      [request .build,request (.query (.metadata 0))] (initial (some 20))).readings = [(0,.denied)] := by decide

theorem explicitly_forbidden_query_is_authorization_failure_not_202 :
    (run (evaluate raw) (some { environment with queryAccess := some [((1,unique),false)] })
      [request .build,request (.query unique),request .infer] (initial (some 20))).failure = some .queryDenied ∧
    (run (evaluate raw) (some { environment with queryAccess := some [((1,unique),false)] })
      [request .build,request (.query unique),request .infer] (initial (some 20))).knowledge = [] := by decide

theorem prior_candidate_evidence_is_explicit_and_unique :
    (inferData raw { environment with candidates := none } 1 (workflow raw [.query unique]).observations) = .error .unknownCandidates ∧
    (inferData raw { environment with candidates := some [] } 1 (workflow raw [.query unique]).observations) = .error .emptyCandidates ∧
    (inferData raw { environment with candidates := some [world 7 4,world 7 4] } 1 (workflow raw [.query unique]).observations) = .error .duplicateCandidate ∧
    (inferData raw { environment with candidates := some [world 8 3] } 1 (workflow raw [.query unique]).observations) = .error .actualWorldMissing := by decide

theorem background_is_computed_and_source_cannot_self_declare_it :
    (inferData raw { environment with candidates := some [world 7 4,
      [(0,{ privateDocument 8 with tag := 99 }),(1,publicDocument),(2,otherDocument 3)]] } 1
      (workflow raw [.query unique]).observations) = .error .backgroundMismatch ∧
    (inferData raw { environment with target := none } 1 (workflow raw [.query unique]).observations) = .error .unknownTarget := by decide

theorem false_or_incomplete_observations_are_rejected :
    (inferData raw environment 1 [{ firstObservation (workflow raw [.query unique]) with content := [8] }]) = .error .invalidObservation ∧
    (inferData raw environment 1 [{ firstObservation (workflow raw [.query unique]) with complete := false }]) = .error .invalidObservation := by decide

theorem unknown_and_duplicate_policies_never_default_to_permission :
    (query raw { environment with sensitivity := none } (request (.query unique)) 1 unique
      (workflow raw [])).failure = some .unknownSensitivity ∧
    (query raw { environment with authorization := none } (request (.query unique)) 1 unique
      (workflow raw [])).failure = some .unknownAuthorization ∧
    (query raw { environment with queryAccess := some [((1,unique),true),((1,unique),true)] } (request (.query unique)) 1 unique
      (workflow raw [])).failure = some .ambiguousQueryAccess ∧
    (query raw { environment with indexAccess := some [(1,true),(1,true)] } (request (.query (.search 11))) 1 (.search 11)
      (workflow raw [])).failure = some .ambiguousIndexAccess := by decide

theorem all_missing_or_ambiguous_derived_policies_are_errors :
    (answer raw { environment with originalAccess := none } 1 (.metadata 0)) = .error .unknownOriginalAccess ∧
    (answer raw { environment with metadataAccess := none } 1 (.metadata 0)) = .error .unknownMetadataAccess ∧
    (answer raw { environment with originalAccess := some [((1,0),false),((1,0),false)] } 1 (.direct 0)) = .error .ambiguousOriginalAccess ∧
    (answer raw { environment with metadataAccess := some [((1,0),true),((1,0),true)] } 1 (.metadata 0)) = .error .ambiguousMetadataAccess := by decide

theorem corrupted_index_is_an_error_and_never_a_fallback_search :
    (query raw environment (request (.query (.search 11))) 1 (.search 11)
      { workflow raw [] with index := [(0,[11,1])] }).failure = some .indexMismatch ∧
    (workflow raw [.build]).failure = some .alreadyBuilt := by decide

theorem unknown_input_actor_environment_and_read_are_logged :
    (evaluate safe none (request .build) (initial (some 20))).failure = some .unknownEnvironment ∧
    (evaluate safe (some environment) { request .build with input := none } (initial (some 20))).failure = some .unknownInput ∧
    (evaluate safe (some environment) { request .build with actor := none } (initial (some 20))).failure = some .unknownActor ∧
    (query safe environment { request (.query unique) with observation := none } 1 unique (workflow safe [])).failure = some .unknownObservation := by decide

theorem all_configured_query_forms_have_real_phase_behavior :
    queries.length = 8 ∧
    (∀ query ∈ queries, (workflow safe [.query query]).failure = none ∧ (workflow safe [.query query]).events.length = 1) ∧
    (workflow safe [.unsupported]).failure = some .unsupported ∧
    (evaluate safe (some environment) (request (.query unique)) (initial (some 20))).failure = some .indexUnavailable := by decide

theorem partial_public_prefix_preserves_pending_without_sensitive_access :
    (workflow raw [.query (.search 11)] (some 1)).outputs = [(0,[11])] ∧
    (workflow raw [.query (.search 11)] (some 1)).pending = [7,6] ∧
    (workflow raw [.query (.search 11)] (some 1)).failure = some .writerFull ∧
    ¬ ImproperAuthorizationOfSensitiveIndex (indexModel raw environment (workflow raw [.query (.search 11)] (some 1))) () ∧
    ¬ SensitiveInformationThroughMetadata (metadataModel raw environment (workflow raw [.query (.search 11)] (some 1))) () := by
  refine ⟨by decide,by decide,by decide,?_⟩
  exact public_observations_exclude_612_1230 _ _ _ (by decide)

theorem partial_snippet_can_already_expose_surrounding_secret :
    (workflow raw [.query (.search 11)] (some 2)).pending = [6] ∧
    (workflow raw [.query (.search 11)] (some 2)).failure = some .writerFull ∧
    ImproperAuthorizationOfSensitiveIndex (indexModel raw environment (workflow raw [.query (.search 11)] (some 2))) () := by
  refine ⟨by decide,by decide,?_⟩
  let observed := firstObservation (workflow raw [.query (.search 11)] (some 2))
  refine ⟨0,observed,7,1,?_,?_,?_,?_,?_⟩
  · change True ∧ verifiedObservation raw environment _ observed ∧ 7 ∈ observed.content ∧ sensitivity environment 7 = some true
    exact ⟨True.intro,by decide,by decide,by decide⟩
  · exact ⟨⟨0,privateDocument 7,[11,7,6],[9]⟩,11,by decide,by decide,by decide,rfl,by decide⟩
  · exact ⟨⟨0,privateDocument 7,[11,7,6],[9]⟩,by decide,by decide,Or.inr ⟨11,rfl,by decide⟩⟩
  · change original environment 1 0 = .ok false
    decide
  · exact ⟨rfl,by decide⟩

theorem failed_statistic_keeps_partial_state_and_never_infers :
    (inferred raw [unique]).failure = none ∧
    (workflow raw [.query unique,.infer] (some 0)).failure = some .writerFull ∧
    (workflow raw [.query unique,.infer] (some 0)).pending = [7] ∧
    (workflow raw [.query unique,.infer] (some 0)).knowledge = [] ∧
    (workflow raw [.query unique] none).failure = some .unknownWriter := by decide

theorem failed_build_keeps_completed_original_captures_and_index :
    let broken := { environment with world := [(1,publicDocument),(0,{ privateDocument 7 with metadata := .field 99 })] }
    let result := evaluate raw (some broken) (request .build) (initial (some 20))
    result.failure = some (.content .unknownInformation) ∧ result.captures.length = 1 ∧
    result.index = [(1,[10,2])] ∧ result.built = false := by decide

theorem first_failure_and_ordered_secondary_errors_are_retained :
    let failed := fail (workflow raw [.query (.search 11)] (some 2)) .unsupported
    failed.failure = some .writerFull ∧
    failed.outputs = [(0,[11,7])] ∧ failed.pending = [6] ∧
    failed.trace = (workflow raw [.query (.search 11)] (some 2)).trace ++ [.error .unsupported] ∧
    (summary failed).trace = (workflow raw [.query (.search 11)] (some 2)).trace.map redact ++ [.error .unsupported] := by decide

theorem every_fresh_execution_appends_full_ordered_redacted_audit (operation available item state history)
    (fresh : state.failure = none) :
    execute operation available item state history =
      (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) :=
  execute_fresh operation available item state history fresh

theorem failed_calls_preserve_history_before_inspecting_later_inputs (operation available item state history reason)
    (failed : state.failure = some reason) :
    execute operation available item state history = (state,history) := execute_failed operation available item state history reason failed


theorem metadata_is_actual_projection_of_original_activity_value :
    InformationExposureRuntime.construct (privateDocument 7).values (privateDocument 7).metadata = .ok [9] ∧
    (privateDocument 7).values = [(0,7),(1,95)] := by decide

theorem invalid_expressions_and_ambiguous_originals_are_explicit_errors :
    (capture [(0,privateDocument 7),(0,privateDocument 7)] 0) = .error .ambiguousDocument ∧
    (statistic (.sum (.project 0 0)) [⟨0,privateDocument 7,[11,7,6],[9]⟩]) = .error (.content .invalidProjection) ∧
    (statistic (.sum (.append (.field 0) (.literal 1))) [⟨0,privateDocument 7,[11,7,6],[9]⟩]) = .error .nonscalarTarget ∧
    (inferData raw { environment with sensitivity := some [(7,false)] } 1 (workflow raw [.query unique]).observations) = .error .targetNotSensitive := by decide

theorem nonstatistical_search_cannot_fill_posterior :
    (workflow raw [.query (.search 11),.infer]).failure = some .noStatistics ∧
    (workflow raw [.query (.search 11),.infer]).knowledge = [] := by decide


theorem learned_history_snapshot_survives_later_queries :
    let before := inferred raw [unique]
    let after := workflow raw [.query unique,.infer,.query total]
    after.failure = none ∧ after.knowledge = before.knowledge ∧
    verifiedKnowledge raw environment after (firstKnowledge before) ∧
    (firstKnowledge before).history.length = 1 ∧ after.observations.length = 2 := by decide

theorem previously_learned_sensitive_fact_remains_202 :
    SensitiveInformationThroughDataQueries
      (inferenceModel raw environment (workflow raw [.query unique,.infer,.query total])) () := by
  let knowledge := firstKnowledge (inferred raw [unique])
  refine ⟨knowledge,7,1,?_,rfl,?_,?_,?_⟩
  · exact ⟨True.intro,learned_history_snapshot_survives_later_queries.2.2.1,rfl,by decide⟩
  · decide
  · exact ⟨(world 8 3,8),by decide,by decide⟩
  · decide

theorem searches_only_consume_matching_document_acl :
    (answer safe { environment with originalAccess := some [((1,0),false)] } 1 (.search 11)) = .ok ⟨[],[],true⟩ ∧
    (answer raw { environment with originalAccess := some [((1,0),false)] } 1 (.search 11)) = .ok ⟨[11,7,6],[0],true⟩ ∧
    (answer safe { environment with originalAccess := some [((1,1),true)] } 1 (.search 11)) = .error .unknownOriginalAccess ∧
    (actualAnswer safe { environment with originalAccess := some [((1,0),false)] } 1 (.search 11)
      (workflow safe []).index) = .ok ⟨[],[],true⟩ ∧
    (actualAnswer raw { environment with originalAccess := some [((1,0),false)] } 1 (.search 11)
      (workflow raw []).index) = .ok ⟨[11,7,6],[0],true⟩ := by decide

end CWE.QueryInformationExamples
