import Vulnology.Mod.IncompleteCleanupRuntime

namespace CWE.IncompleteCleanupExamples
open IncompleteCleanupRuntime

def declaration : Declaration := ⟨some .supporting,some .eraseAndRelease,some .eraseThenRelease,
  some [(0,true),(7,true),(8,false),(9,true)]⟩
def environment : Environment := ⟨some [(1,declaration),(2,declaration)]⟩
def safeCode : Code := ⟨some [.erase .full,.release,.finish]⟩
def omittedErase : Code := ⟨some [.release,.finish]⟩
def omittedRelease : Code := ⟨some [.erase .full,.finish]⟩
def noCleanup : Code := ⟨some [.finish]⟩
def reversed : Code := ⟨some [.release,.erase .full,.finish]⟩
def partialErase : Code := ⟨some [.erase (.prefix 1),.release,.finish]⟩
def oversizedAfterPrefix : Code := ⟨some [.erase (.prefix 1),.erase (.prefix 3),.release,.finish]⟩
def request (occurrence : Nat) (input : Input) : Request := ⟨occurrence,some input⟩
def inputs (words : List Int := [7,8]) : List Input := [.acquire 1 11 0 2 words,.use 1 0,.endUse 1]
def workflow (code : Code := safeCode) (host : Environment := environment)
    (steps : List Input := inputs) (history : List Audit := []) : ActualRun :=
  capture history ((steps.zipIdx).map fun entry => ⟨code,some host,request entry.2 entry.1⟩)
def pointer : Pointer := ⟨0,1,⟨.structure 1,some 2⟩,none⟩
def omittedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow omittedErase) 2 []).1.toOption.get (by rfl)
def omittedNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow omittedErase) 2 []).1.toOption.get (by rfl)
def safeLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow safeCode) 2 []).1.toOption.get (by rfl)
def safeNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow safeCode) 2 []).1.toOption.get (by rfl)

theorem actual_use_and_host_end_with_omitted_erasure_is_459 :
    IncompleteCleanup omittedLiteral pointer 10 := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem omission_in_actual_two_stage_process_retains_original_sensitive_cell :
    IncompleteMultistepCleanup omittedNote 10 := by
  refine ⟨⟨rfl,⟨rfl,rfl⟩,Or.inr rfl,rfl⟩,.erase,.release,.erase,pointer,10,⟨1,0,7⟩,?_,
    ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,⟨rfl,rfl⟩,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,
    ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,by decide,rfl,by decide⟩⟩
  decide

theorem safe_implementation_genuinely_reads_overwrites_and_releases :
    (TypedResourceProtocol.lookupAddress (workflow safeCode).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) = some ([0,0],false) ∧
    (workflow safeCode).result.state.failure = none ∧
    safeLiteral.completedAsRequired pointer 12 = some true := by
  exact ⟨rfl,rfl,rfl⟩

theorem completed_actual_cleanup_excludes_literal_defect :
    ¬ IncompleteCleanup safeLiteral pointer 12 := completed_cleanup_excludes_459 (by rfl)

theorem partial_overwrite_keeps_prior_cells_and_stops_before_release :
    (TypedResourceProtocol.lookupAddress (workflow oversizedAfterPrefix).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) = some ([0,8],true) ∧
    (workflow oversizedAfterPrefix).result.state.failure = some (.primitive .oversizedClear) ∧
    (workflow oversizedAfterPrefix).result.state.pending = [.erase (.prefix 3),.release,.finish] := by
  exact ⟨rfl,rfl,rfl⟩

theorem release_before_clear_preserves_actual_residue_and_first_error :
    (TypedResourceProtocol.lookupAddress (workflow reversed).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) = some ([7,8],false) ∧
    (workflow reversed).result.state.failure = some (.primitive (.heap .released)) ∧
    (workflow reversed).result.state.pending = [.erase .full,.finish] := by
  exact ⟨rfl,rfl,rfl⟩

theorem unknown_body_is_retained_in_runtime_and_inspection_diagnostics :
    (workflow ⟨none⟩).result.state.failure = some .unknownBody ∧
    (observeLiteral (workflow ⟨none⟩) 2 []).1 = .error .unknownBody ∧
    (observeLiteral (workflow ⟨none⟩) 2 []).2 = [⟨.literal,2,.unknownBody⟩] := by
  exact ⟨rfl,rfl,rfl⟩

def noRoutineLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow noCleanup) 2 []).1.toOption.get (by rfl)
def noRoutineNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow noCleanup) 2 []).1.toOption.get (by rfl)
def missingSensitivity : Environment := ⟨some [(1,{declaration with sensitivity := none})]⟩
def missingProcess : Environment := ⟨some [(1,{declaration with process := none})]⟩
def literalWithoutSensitivity : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow omittedErase missingSensitivity) 2 []).1.toOption.get (by rfl)
def literalWithoutProcess : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow omittedErase missingProcess) 2 []).1.toOption.get (by rfl)
def partialLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow partialErase) 2 []).1.toOption.get (by rfl)
def releaseOmittedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow omittedRelease) 2 []).1.toOption.get (by rfl)
def reversedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow reversed) 2 []).1.toOption.get (by rfl)
def oversizedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow oversizedAfterPrefix) 2 []).1.toOption.get (by rfl)

theorem literal_omission_requires_no_multistep_routine :
    IncompleteCleanup noRoutineLiteral pointer 8 := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 8; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
theorem no_executed_cleanup_stage_does_not_establish_the_relationship_refinement :
    ¬ IncompleteMultistepCleanup noRoutineNote 8 := by
  rintro ⟨scope,_⟩
  have absent : false = true := scope.2.2.2
  cases absent
theorem literal_cleanup_does_not_require_sensitivity_or_multistep_evidence :
    IncompleteCleanup literalWithoutSensitivity pointer 10 ∧
    IncompleteCleanup literalWithoutProcess pointer 10 := by
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
    ⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩⟩
theorem unknown_sensitive_data_or_process_is_an_explicit_refinement_error :
    (observeMultistep (workflow omittedErase missingSensitivity) 2 []).1 = .error .unknownSensitivity ∧
    (observeMultistep (workflow omittedErase missingProcess) 2 []).1 = .error .unknownProcess ∧
    (observeMultistep (workflow omittedErase missingSensitivity) 2 []).2 = [⟨.multistep,2,.unknownSensitivity⟩] := by
  exact ⟨rfl,rfl,rfl⟩
theorem partial_erasure_and_omitted_release_are_distinct_literal_defects :
    IncompleteCleanup partialLiteral pointer 12 ∧ IncompleteCleanup releaseOmittedLiteral pointer 10 := by
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 12; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
    ⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩⟩
theorem positively_known_cleanup_failures_preserve_literal_defects :
    IncompleteCleanup reversedLiteral pointer 10 ∧ IncompleteCleanup oversizedLiteral pointer 10 := by
  exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
    ⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩⟩

def zeroSafeLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow safeCode environment (inputs [0,0])) 2 []).1.toOption.get (by rfl)
def zeroOmittedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow omittedErase environment (inputs [0,0])) 2 []).1.toOption.get (by rfl)
def zeroSafeNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow safeCode environment (inputs [0,0])) 2 []).1.toOption.get (by rfl)
theorem equal_final_zero_bytes_do_not_replace_actual_required_erasure :
    zeroSafeLiteral.completedAsRequired pointer 12 = some true ∧
    zeroOmittedLiteral.completedAsRequired pointer 10 = some false ∧
    (TypedResourceProtocol.lookupAddress (workflow safeCode environment (inputs [0,0])).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) =
    (TypedResourceProtocol.lookupAddress (workflow omittedErase environment (inputs [0,0])).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) := by
  exact ⟨rfl,rfl,rfl⟩
theorem overwriting_the_same_numeric_word_removes_original_information :
    ¬ IncompleteMultistepCleanup zeroSafeNote 12 := by
  rintro ⟨_,first,second,crucial,resource,moment,information,_,_,_,_,_,_,_,_,_,_,residue⟩
  have origin : information ∈ [⟨1,0,0⟩,⟨1,1,0⟩] := residue.2.2.2.1
  have untouched : 2 ≤ information.index := residue.2.2.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at origin
  rcases origin with same | same
  · rw [same] at untouched
    exact (by decide : ¬ (2 ≤ 0)) untouched
  · rw [same] at untouched
    exact (by decide : ¬ (2 ≤ 1)) untouched

def reuse : ActualRun := capture [] [
  ⟨omittedErase,some environment,request 0 (.acquire 1 11 0 2 [7,8])⟩,
  ⟨omittedErase,some environment,request 1 (.use 1 0)⟩,
  ⟨omittedErase,some environment,request 2 (.endUse 1)⟩,
  ⟨safeCode,some environment,request 3 (.acquire 2 22 0 2 [0,0])⟩]
def reusedHistoricalLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral reuse 2 []).1.toOption.get (by rfl)
theorem address_reuse_uses_newest_backing_without_changing_historical_fact :
    (TypedResourceProtocol.lookupAddress reuse.result.state.resource.heap.resources 0).map
      (fun resource => (resource.lifetime,resource.words,resource.live)) = some (2,[0,0],true) ∧
    IncompleteCleanup reusedHistoricalLiteral pointer 10 := by
  exact ⟨rfl,actual_use_and_host_end_with_omitted_erasure_is_459⟩

def changedEnvironment : Environment := ⟨some [(1,{declaration with role := some .permanent,obligation := some .release,sensitivity := some [(7,false)]})]⟩
def changedMetadata : ActualRun := capture [] [
  ⟨omittedErase,some environment,request 0 (.acquire 1 11 0 2 [7,8])⟩,
  ⟨omittedErase,some changedEnvironment,request 1 (.use 1 0)⟩,
  ⟨omittedErase,some changedEnvironment,request 2 (.endUse 1)⟩]
def originalDeclarationLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral changedMetadata 2 []).1.toOption.get (by rfl)
theorem later_host_metadata_does_not_reinterpret_original_obligation :
    IncompleteCleanup originalDeclarationLiteral pointer 10 :=
  actual_use_and_host_end_with_omitted_erasure_is_459

def unusedRun : ActualRun := workflow noCleanup environment [.acquire 1 11 0 2 [7,8],.endUse 1]
def unusedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral unusedRun 1 []).1.toOption.get (by rfl)
theorem allocation_without_actual_use_is_not_459 : ¬ IncompleteCleanup unusedLiteral pointer 6 := by
  rintro ⟨_,_,used,_,_,_⟩
  rcases used with ⟨moment,_,index,epoch,event⟩
  change unusedRun.result.state.trace[moment]? = some (.used pointer index epoch) at event
  have member := List.mem_map_of_mem (f := redact) (List.mem_of_getElem? event)
  change SummaryEvent.used index ∈ [.attempt,.acquired,.attempt,.started,.stage .finish,.completed .finish,.ended 0] at member
  simp at member

theorem still_needed_resource_has_no_fabricated_cleanup_deadline :
    (observeLiteral (workflow safeCode environment [.acquire 1 11 0 2 [7,8],.use 1 0]) 1 []).1 = .error .notCleanupBoundary ∧
    (observeLiteral (workflow safeCode environment [.acquire 1 11 0 2 [7,8],.unknownBoundary 1]) 1 []).2 =
      [⟨.literal,1,.notCleanupBoundary⟩] := by
  exact ⟨rfl,rfl⟩

def permanentLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow noCleanup changedEnvironment) 2 []).1.toOption.get (by rfl)
theorem ordinary_permanent_resource_is_outside_literal_supporting_role :
    ¬ IncompleteCleanup permanentLiteral pointer 8 := by
  rintro ⟨_,⟨_,role⟩,_,_,_,_⟩
  change Role.permanent = .temporary ∨ Role.permanent = .supporting at role
  rcases role with same | same <;> cases same

def initialAudit : Audit := ⟨99,⟨0,0,0,some .unknownInput,[.error .unknownInput]⟩⟩
def initialDiagnostic : Diagnostic := ⟨.multistep,99,.unknownProcess⟩
theorem ordered_audit_and_preexisting_inspection_errors_are_retained :
    (workflow reversed environment inputs [initialAudit]).result.history.length = 4 ∧
    (workflow reversed environment inputs [initialAudit]).result.history[0]? = some initialAudit ∧
    ((workflow reversed environment inputs [initialAudit]).result.history[3]?).map (fun audit => audit.outcome.trace) =
      some [.attempt,.acquired,.attempt,.used 0,.attempt,.started,.stage .release,.completed .release,
        .stage (.erase .full),.error (.primitive (.heap .released)),.ended 2] ∧
    (observeLiteral (workflow ⟨none⟩) 2 [initialDiagnostic]).2 =
      [initialDiagnostic,⟨.literal,2,.unknownBody⟩] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def reversedNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow reversed) 2 []).1.toOption.get (by rfl)
theorem actual_release_makes_required_same_lifetime_erasure_impossible :
    IncompleteMultistepCleanup reversedNote 10 := by
  refine ⟨⟨rfl,⟨rfl,rfl⟩,Or.inr rfl,rfl⟩,.erase,.release,.erase,pointer,10,⟨1,0,7⟩,?_,
    ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,⟨rfl,rfl⟩,rfl⟩,Or.inr ⟨rfl,rfl,rfl,⟨.full,[.finish],rfl⟩,by decide⟩,
    ⟨rfl,rfl,rfl⟩,rfl,⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩,
    ⟨rfl,rfl,rfl,by decide,rfl,by decide⟩⟩
  decide

def completedWithoutReturn : Code := ⟨some [.erase .full,.release]⟩
def completedWithoutReturnLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral (workflow completedWithoutReturn) 2 []).1.toOption.get (by rfl)
theorem handler_error_does_not_invent_missing_already_completed_cleanup :
    (workflow completedWithoutReturn).result.state.failure = some .unterminated ∧
    completedWithoutReturnLiteral.completedAsRequired pointer 11 = some true ∧
    ¬ IncompleteCleanup completedWithoutReturnLiteral pointer 11 := by
  exact ⟨rfl,rfl,completed_cleanup_excludes_459 (by rfl)⟩

def explicitSuffix : Code := ⟨some [.erase .full,.release,.finish,.unsupported]⟩
theorem successful_return_retains_stopped_suffix_without_inventing_its_errors :
    (workflow explicitSuffix).result.state.failure = none ∧
    (workflow explicitSuffix).result.state.pending = [.unsupported] := by exact ⟨rfl,rfl⟩

def failedThenContinued : ActualRun := capture [] [
  ⟨reversed,some environment,request 0 (.acquire 1 11 0 2 [7,8])⟩,
  ⟨reversed,some environment,request 1 (.use 1 0)⟩,
  ⟨reversed,some environment,request 2 (.endUse 1)⟩,
  ⟨safeCode,some environment,request 3 (.acquire 2 22 0 2 [0,0])⟩]
theorem first_error_blocks_later_host_effects_and_audit_replacement :
    failedThenContinued.result.state.failure = some (.primitive (.heap .released)) ∧
    failedThenContinued.result.state.resource.heap.nextLifetime = 2 ∧
    failedThenContinued.result.history.length = 3 ∧
    (observeLiteral failedThenContinued 3 []).1 = .error .notCleanupBoundary := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem unknown_or_ambiguous_host_metadata_never_allocates_a_fabricated_resource :
    (workflow safeCode ⟨none⟩ [.acquire 1 11 0 2 [7,8]]).result.state.failure = some .unknownDeclarations ∧
    (workflow safeCode ⟨some [(1,declaration),(1,declaration)]⟩ [.acquire 1 11 0 2 [7,8]]).result.state.failure = some .ambiguousDeclaration ∧
    (workflow safeCode ⟨none⟩ [.acquire 1 11 0 2 [7,8]]).result.state.resource.heap.nextLifetime = 1 := by
  exact ⟨rfl,rfl,rfl⟩

theorem ambiguous_sensitivity_remains_an_error_even_if_values_agree :
    (observeMultistep (workflow omittedErase ⟨some [(1,{declaration with sensitivity := some [(7,true),(7,true),(8,false)]})]⟩) 2 []).1 =
      .error .ambiguousSensitivity := by rfl

theorem unsupported_source_is_an_explicit_error_with_full_stopped_suffix :
    (workflow ⟨some [.erase (.prefix 1),.unsupported,.release,.finish]⟩).result.state.failure = some .unsupported ∧
    (workflow ⟨some [.erase (.prefix 1),.unsupported,.release,.finish]⟩).result.state.pending = [.unsupported,.release,.finish] ∧
    (TypedResourceProtocol.lookupAddress (workflow ⟨some [.erase (.prefix 1),.unsupported,.release,.finish]⟩).result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) = some ([0,8],true) ∧
    (observeLiteral (workflow ⟨some [.erase (.prefix 1),.unsupported,.release,.finish]⟩) 2 []).1 = .error .unsupported := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def unreadSensitiveCellNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep (workflow omittedErase environment (inputs [8,7])) 2 []).1.toOption.get (by rfl)
theorem using_one_public_field_still_requires_removing_other_sensitive_resource_data :
    IncompleteMultistepCleanup unreadSensitiveCellNote 10 ∧
    (workflow omittedErase environment (inputs [8,7])).result.state.resource.heap.events.length = 3 := by
  refine ⟨?_,rfl⟩
  refine ⟨⟨rfl,⟨rfl,rfl⟩,Or.inr rfl,rfl⟩,.erase,.release,.erase,pointer,10,⟨1,1,7⟩,?_,
    ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,⟨rfl,rfl⟩,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,
    ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,by decide,rfl,by decide⟩⟩
  decide

def retries : ActualRun := capture [] [
  ⟨omittedRelease,some environment,request 0 (.acquire 1 11 0 2 [0,0])⟩,
  ⟨omittedRelease,some environment,request 1 (.use 1 0)⟩,
  ⟨omittedRelease,some environment,request 2 (.endUse 1)⟩,
  ⟨omittedErase,some environment,request 3 (.endUse 1)⟩]
def retryOriginalLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral retries 2 []).1.toOption.get (by rfl)
def retryCompletedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral retries 3 []).1.toOption.get (by rfl)
def retryCompletedNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep retries 3 []).1.toOption.get (by rfl)
theorem completed_erasure_survives_retry_without_revoking_prior_incomplete_release :
    IncompleteCleanup retryOriginalLiteral pointer 10 ∧
    retryCompletedLiteral.completedAsRequired pointer 17 = some true ∧
    ¬ IncompleteMultistepCleanup retryCompletedNote 17 := by
  refine ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 10; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,rfl,?_⟩
  rintro ⟨_,first,second,crucial,resource,moment,information,_,_,_,_,_,_,_,_,_,_,residue⟩
  have origin : information ∈ [⟨1,0,0⟩,⟨1,1,0⟩] := residue.2.2.2.1
  have untouched : 2 ≤ information.index := residue.2.2.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at origin
  rcases origin with same | same
  · rw [same] at untouched
    exact (by decide : ¬ (2 ≤ 0)) untouched
  · rw [same] at untouched
    exact (by decide : ¬ (2 ≤ 1)) untouched

def isolated : ActualRun := capture [] [
  ⟨omittedErase,some environment,request 0 (.acquire 1 11 0 2 [0,0])⟩,
  ⟨omittedErase,some environment,request 1 (.use 1 0)⟩,
  ⟨safeCode,some environment,request 2 (.acquire 2 22 4 2 [0,0])⟩,
  ⟨safeCode,some environment,request 3 (.use 2 0)⟩,
  ⟨safeCode,some environment,request 4 (.endUse 2)⟩,
  ⟨omittedErase,some environment,request 5 (.endUse 1)⟩]
def isolatedLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral isolated 5 []).1.toOption.get (by rfl)
def isolatedNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep isolated 5 []).1.toOption.get (by rfl)
theorem another_pointer_erasure_never_satisfies_this_resource_obligation :
    IncompleteCleanup isolatedLiteral pointer 23 ∧ IncompleteMultistepCleanup isolatedNote 23 := by
  refine ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨3,by change 3 < 23; decide,0,1,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,?_⟩
  refine ⟨⟨rfl,⟨rfl,rfl⟩,Or.inr rfl,rfl⟩,.erase,.release,.erase,pointer,23,⟨1,0,0⟩,?_,
    ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,⟨rfl,⟨rfl,rfl⟩⟩,
    ⟨rfl,⟨rfl,rfl⟩,rfl⟩,Or.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,
    ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩,⟨rfl,rfl,rfl,by decide,rfl,by decide⟩⟩
  decide

def repeatedUse : ActualRun := capture [] [
  ⟨omittedRelease,some environment,request 0 (.acquire 1 11 0 2 [0,0])⟩,
  ⟨omittedRelease,some environment,request 1 (.use 1 0)⟩,
  ⟨omittedRelease,some environment,request 2 (.endUse 1)⟩,
  ⟨omittedErase,some environment,request 3 (.use 1 0)⟩,
  ⟨omittedErase,some environment,request 4 (.endUse 1)⟩]
def repeatedUseLiteral : SupportingResourceCleanup Pointer Nat :=
  (observeLiteral repeatedUse 4 []).1.toOption.get (by rfl)
def repeatedUseNote : MultistepSupportingCleanup Nat CleanupStage Pointer Nat Information :=
  (observeMultistep repeatedUse 4 []).1.toOption.get (by rfl)
theorem actual_new_use_requires_fresh_cleanup_without_resurrecting_old_same_value_epoch :
    IncompleteCleanup repeatedUseLiteral pointer 19 ∧
    ¬ repeatedUseNote.mustRemove 19 pointer 19 ⟨1,0,0⟩ ∧
    repeatedUseNote.mustRemove 19 pointer 19 ⟨2,0,0⟩ := by
  refine ⟨⟨⟨rfl,rfl⟩,⟨rfl,Or.inr rfl⟩,⟨12,by change 12 < 19; decide,0,2,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,?_,?_⟩
  · rintro ⟨_,_,_,_,member⟩
    change (⟨1,0,0⟩ : Information) ∈ [⟨2,0,0⟩,⟨2,1,0⟩] at member
    simp at member
  · exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,by decide⟩

def failedThenRetry : ActualRun := capture [] [
  ⟨reversed,some environment,request 0 (.acquire 1 11 0 2 [7,8])⟩,
  ⟨reversed,some environment,request 1 (.use 1 0)⟩,
  ⟨reversed,some environment,request 2 (.endUse 1)⟩,
  ⟨safeCode,some environment,request 3 (.endUse 1)⟩]
theorem first_error_blocks_even_a_later_cleanup_retry :
    failedThenRetry.result.state.failure = some (.primitive (.heap .released)) ∧
    failedThenRetry.result.history.length = 3 ∧
    (observeLiteral failedThenRetry 3 []).1 = .error .notCleanupBoundary ∧
    (TypedResourceProtocol.lookupAddress failedThenRetry.result.state.resource.heap.resources 0).map
      (fun resource => (resource.words,resource.live)) = some ([7,8],false) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end CWE.IncompleteCleanupExamples
