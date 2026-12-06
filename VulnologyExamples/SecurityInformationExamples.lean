import Vulnology.Mod.SecurityInformationRuntime

namespace CWE.SecurityInformationExamples
open SecurityInformationRuntime

abbrev attack : Datum := ⟨.external,.executable,true⟩
abbrev benign : Datum := ⟨.external,.document,true⟩
abbrev internal : Datum := ⟨.internal,.executable,true⟩
abbrev ordinary : Datum := ⟨.external,.document,false⟩
def environment : Environment := ⟨[(.attack,attack),(.benign,benign),(.internal,internal),(.ordinary,ordinary)]⟩
abbrev request (input : Input) : Request := ⟨221,some input⟩
def captureOnly (edit : Edit) (channel : Channel := .record) (key : Key := .attack) (credits : Option Nat := some 8) : Machine :=
  evaluate edit (some environment) (request (.capture key channel)) (initial credits)
def workflow (edit : Edit) (key : Key := .attack) (channel : Channel := .record) : Machine :=
  run (evaluate edit) (some environment)
    [request (.capture key channel),request (.decide key channel),request (.analyze key channel)] (initial (some 8))
def analyzeAfter (edit : Edit) (channel : Channel := .record) : Machine :=
  evaluate edit (some environment) (request (.analyze .attack channel)) (captureOnly edit channel)
abbrev actual (channel : Channel := .record) (key : Key := .attack) : Capture := ⟨0,key,channel⟩
abbrev headEntry : Entry := ⟨0,.attack,[.origin .external]⟩
abbrev corruptedEntry : Entry := ⟨0,.attack,[.origin .external,.nature .document,.padding]⟩
abbrev shortAnalysis : Use := ⟨.attack,.record,.analysis,.failed .missingNature,[(.record,headEntry)],[actual .record]⟩
abbrev badDecision : Use := ⟨.attack,.record,.decision,.decision true,[(.record,corruptedEntry)],[actual .record]⟩

abbrev keys : List Key := [.attack,.benign,.internal,.ordinary,.unknown]
abbrev knownKeys : List Key := [.attack,.benign,.internal,.ordinary]
abbrev channels : List Channel := [.record,.display,.process]
def inputs : List Input := keys.flatMap (fun key => channels.flatMap (fun channel =>
  [.capture key channel,.decide key channel,.analyze key channel])) ++ [.unsupported]
def legal : List (Key × Channel) := knownKeys.flatMap (fun key => channels.map (fun channel => (key,channel)))
theorem finite_raw_domain_is_complete (input : Input) : input ∈ inputs := by
  cases input with
  | capture key channel => cases key <;> cases channel <;> decide
  | decide key channel => cases key <;> cases channel <;> decide
  | analyze key channel => cases key <;> cases channel <;> decide
  | unsupported => decide
theorem finite_domain_cardinality : inputs.length = 46 ∧ legal.length = 12 := ⟨rfl,rfl⟩
private theorem legal_certificates : legal.all (fun pair => certificate environment (workflow .preserve pair.1 pair.2)) = true := by decide
private theorem legal_progress : legal.all (fun pair =>
  let result := workflow .preserve pair.1 pair.2
  result.failure.isNone && result.captures.length == 1 && result.uses.length == 2) = true := by decide
theorem all_legal_workflows_preserve_security_and_complete (pair : Key × Channel) (approved : pair ∈ legal) :
    Safe environment (workflow .preserve pair.1 pair.2) ∧
    (workflow .preserve pair.1 pair.2).failure = none ∧
    (workflow .preserve pair.1 pair.2).captures.length = 1 ∧ (workflow .preserve pair.1 pair.2).uses.length = 2 := by
  refine ⟨certificate_sound _ _ (List.all_eq_true.mp legal_certificates pair approved),?_⟩
  simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,and_assoc] using List.all_eq_true.mp legal_progress pair approved

theorem every_raw_input_has_explicit_behavior : inputs.all (fun input =>
    let result := evaluate .preserve (some environment) (request input) (initial (some 8))
    match input with
    | .unsupported => result.failure == some .unsupported
    | .capture key _ => if key == .unknown then result.failure == some .unknownSource else result.failure.isNone
    | .decide key _ | .analyze key _ => if key == .unknown then result.failure == some .unknownSource else result.failure == some .missingRecord) = true := by decide

theorem improper_recording_drives_actual_incorrect_decision :
    InformationLossOrOmission (lossModel environment (workflow .corrupt)) () := by
  refine ⟨trivial,(actual .record,badDecision),badDecision,⟨by decide,attack,rfl,rfl⟩,Or.inr ⟨attack,corruptedEntry,rfl,by decide,rfl,by decide⟩,
    ⟨rfl,by decide,by decide,rfl,rfl,rfl,rfl⟩,Or.inl ⟨attack,true,rfl,rfl,rfl,by decide,rfl⟩⟩

theorem missing_record_hampers_actual_later_analysis :
    InformationLossOrOmission (lossModel environment (analyzeAfter .discard)) () := by
  let use : Use := ⟨.attack,.record,.analysis,.failed .missingRecord,[],[actual .record]⟩
  refine ⟨trivial,(actual .record,use),use,⟨by decide,attack,rfl,rfl⟩,Or.inl ?_,⟨rfl,by decide,by decide,rfl,rfl,rfl,rfl⟩,
    Or.inr ⟨attack,rfl,rfl,by decide,rfl⟩⟩
  rintro ⟨entry,present,_⟩; change entry ∈ [] at present; cases present

theorem truncated_record_hampers_actual_later_analysis :
    InformationLossOrOmission (lossModel environment (analyzeAfter .head)) () := by
  refine ⟨trivial,(actual .record,shortAnalysis),shortAnalysis,⟨by decide,attack,rfl,rfl⟩,
    Or.inr ⟨attack,headEntry,rfl,by decide,rfl,by decide⟩,
    ⟨rfl,by decide,by decide,rfl,rfl,rfl,rfl⟩,Or.inr ⟨attack,rfl,rfl,by decide,rfl⟩⟩

private theorem head_is_222 (channel : Channel) :
    TruncationOfSecurityRelevantInformation (truncationModel environment (captureOnly .head channel)) () := by
  refine ⟨trivial,actual channel,(actual channel,headEntry),⟨attack,rfl,rfl⟩,⟨by cases channel <;> decide,by cases channel <;> decide,rfl⟩,rfl,?_,?_⟩
  · have cut : actualReduction environment (actual channel,headEntry) := ⟨attack,rfl,by cases channel <;> decide,by cases channel <;> decide⟩
    cases channel
    · exact Or.inr (Or.inl ⟨rfl,cut⟩)
    · exact Or.inl ⟨rfl,cut⟩
    · exact Or.inr (Or.inr ⟨rfl,cut⟩)
  · exact ⟨attack,.benign,benign,.head,rfl,rfl,Or.inr (by decide),by decide,rfl,rfl⟩
theorem record_display_and_processing_truncation_are_222 (channel : Channel) :
    TruncationOfSecurityRelevantInformation (truncationModel environment (captureOnly .head channel)) () := head_is_222 channel

theorem semantic_boundary_cut_is_not_just_a_prefix :
    TruncationOfSecurityRelevantInformation (truncationModel environment (captureOnly .withoutOrigin)) () ∧
    (transform .withoutOrigin (payload attack)) = [.nature .executable,.padding] ∧
    ¬ (transform .withoutOrigin (payload attack)).IsPrefix (payload attack) := by
  refine ⟨?_,rfl,by decide⟩
  let entry : Entry := ⟨0,.attack,[.nature .executable,.padding]⟩
  refine ⟨trivial,actual .record, (actual .record,entry),⟨attack,rfl,rfl⟩,⟨by decide,by decide,rfl⟩,rfl,
    Or.inr (Or.inl ⟨rfl,attack,rfl,by decide,by decide⟩),?_⟩
  exact ⟨attack,.internal,internal,.withoutOrigin,rfl,rfl,Or.inl (by decide),by decide,rfl,rfl⟩

theorem obscurity_is_new_after_the_same_projection :
    payload attack ≠ payload benign ∧ project .head (payload attack) = project .head (payload benign) ∧
    attack.nature ≠ benign.nature ∧ payload attack ≠ payload internal ∧
    project .withoutOrigin (payload attack) = project .withoutOrigin (payload internal) := ⟨by decide,rfl,by decide,by decide,rfl⟩

theorem truncation_without_later_use_does_not_establish_221 :
    TruncationOfSecurityRelevantInformation (truncationModel environment (captureOnly .head)) () ∧
    ¬ InformationLossOrOmission (lossModel environment (captureOnly .head)) () :=
  ⟨head_is_222 .record,correct_uses_exclude_loss _ _ (by decide)⟩
theorem improper_record_without_use_does_not_establish_221 :
    ¬ InformationLossOrOmission (lossModel environment (captureOnly .corrupt)) () := correct_uses_exclude_loss _ _ (by decide)
theorem missing_record_without_use_does_not_establish_221 :
    ¬ InformationLossOrOmission (lossModel environment (captureOnly .discard)) () := correct_uses_exclude_loss _ _ (by decide)
theorem same_input_correct_and_corrupted_decisions_differ :
    (workflow .preserve).uses.head?.map Use.outcome = some (.decision false) ∧
    (workflow .corrupt).uses.head? = some badDecision ∧ (workflow .corrupt).failure = none := ⟨rfl,rfl,rfl⟩

theorem full_outputs_preserve_both_properties : Safe environment (workflow .preserve) := certificate_sound _ _ (by decide)

theorem unknown_and_ambiguous_inputs_have_no_fallback :
    (evaluate .preserve none (request (.capture .attack .record)) (initial (some 8))).failure = some .unknownEnvironment ∧
    (evaluate .preserve (some environment) ⟨221,none⟩ (initial (some 8))).failure = some .unknownInput ∧
    (captureOnly .preserve .record .unknown).failure = some .unknownSource ∧
    (evaluate .preserve (some ⟨environment.sources ++ [(.attack,attack)]⟩) (request (.capture .attack .record)) (initial (some 8))).failure = some .ambiguousSource ∧
    (evaluate .preserve (some ⟨environment.sources ++ [(.attack,attack)]⟩) (request (.capture .attack .record)) (initial (some 8))).captures = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate_fields_are_explicit_errors :
    readNature [.nature .executable,.nature .executable] = .error .ambiguousNature ∧
    readOrigin [.origin .external,.origin .external] = .error .ambiguousOrigin ∧
    interpret .decision [] = .error .missingNature := ⟨rfl,rfl,rfl⟩

theorem partial_writer_failure_preserves_cells_pending_and_error :
    (captureOnly .preserve .record .attack (some 1)).outputs = [(.record,headEntry)] ∧
    (captureOnly .preserve .record .attack (some 1)).pending = [.nature .executable,.padding] ∧
    (captureOnly .preserve .record .attack (some 1)).failure = some .writerFull ∧
    (captureOnly .preserve .record .attack (some 1)).trace.length = 3 := ⟨rfl,rfl,rfl,rfl⟩

theorem unknown_writer_preserves_admitted_capture :
    (captureOnly .preserve .record .attack none).captures = [actual .record] ∧
    (captureOnly .preserve .record .attack none).outputs = [(.record,⟨0,.attack,[]⟩)] ∧
    (captureOnly .preserve .record .attack none).pending = payload attack ∧
    (captureOnly .preserve .record .attack none).failure = some .unknownWriter := ⟨rfl,rfl,rfl,rfl⟩

theorem first_error_partial_state_and_history_are_stable (edit available requests item state reason history) (failed : state.failure = some reason) :
    evaluate edit available item state = state ∧ run (evaluate edit) available requests state = state ∧
    execute (evaluate edit) available item state history = (state,history) :=
  ⟨evaluate_failed _ _ _ _ _ failed,run_failed _ _ _ _ _ failed,execute_failed _ _ _ _ _ _ failed⟩
theorem every_fresh_execution_appends_exact_audit (operation available item state history) (fresh : state.failure = none) :
    execute operation available item state history =
      (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) := execute_fresh _ _ _ _ _ fresh

def deny : Operation := fun _ _ state => match state.failure with | some _ => state | none => reject state .unsupported
theorem deny_all_does_not_prove_legitimate_availability :
    Safe environment (deny (some environment) (request (.capture .attack .record)) (initial (some 8))) ∧
    (deny (some environment) (request (.capture .attack .record)) (initial (some 8))).captures = [] :=
  ⟨certificate_sound _ _ (by decide),rfl⟩
theorem forged_report_does_not_create_actual_cells :
    let reported := { captureOnly .discard with reportedCells := 3 }
    reported.outputs = [] ∧ reported.reportedCells = 3 := ⟨rfl,rfl⟩

theorem harmless_padding_cut_preserves_decision_and_analysis :
    ¬ InformationLossOrOmission (lossModel environment (workflow .withoutPadding)) () ∧
    ¬ TruncationOfSecurityRelevantInformation (truncationModel environment (workflow .withoutPadding)) () := by
  refine ⟨correct_uses_exclude_loss _ _ (by decide),?_⟩
  rintro ⟨_,info,⟨captured,entry⟩,_,⟨present,written,_⟩,_,_,ambiguous⟩
  change captured ∈ [actual .record] at present
  have same := List.mem_singleton.mp present
  subst captured
  change entry ∈ [⟨0,.attack,[.origin .external,.nature .executable]⟩] at written
  have same := List.mem_singleton.mp written
  subst entry
  rcases ambiguous with ⟨datum,key,other,projection,known,otherKnown,different,_,left,right⟩
  change Except.ok attack = Except.ok datum at known
  have same := Except.ok.inj known
  subst datum
  cases key <;> cases projection <;>
    simp_all [original,environment,CheckedInput.lookupUnique,payload,project,attack,benign,internal,ordinary]

theorem ordinary_information_truncation_has_no_security_relevance :
    ¬ TruncationOfSecurityRelevantInformation (truncationModel environment (captureOnly .head .record .ordinary)) () := by
  rintro ⟨_,info,⟨captured,entry⟩,relevant,⟨present,_,_⟩,same,_,_⟩
  change captured = info at same
  subst info
  change captured ∈ [actual .record .ordinary] at present
  have same := List.mem_singleton.mp present
  subst captured
  rcases relevant with ⟨datum,known,flag⟩
  change Except.ok ordinary = Except.ok datum at known
  have same := Except.ok.inj known
  subst datum
  change false = true at flag
  cases flag

theorem existing_equal_meanings_are_not_new_obscurity :
    payload benign = payload ordinary ∧
    ¬ (benign.origin ≠ ordinary.origin ∨ benign.nature ≠ ordinary.nature) := ⟨rfl,by decide⟩

theorem valid_but_wrong_recording_is_not_truncation :
    ¬ TruncationOfSecurityRelevantInformation (truncationModel environment (workflow .corrupt)) () := by
  apply no_actual_truncation_excludes_222
  rintro ⟨captured,entry⟩ ⟨present,written,_⟩
  change captured ∈ [actual .record] at present
  have same := List.mem_singleton.mp present
  subst captured
  change entry ∈ [corruptedEntry] at written
  have same := List.mem_singleton.mp written
  subst entry
  have noReduction : ¬ actualReduction environment (actual .record,corruptedEntry) := by
    rintro ⟨datum,_,_,shorter⟩
    change 3 < 3 at shorter
    exact Nat.lt_irrefl _ shorter
  exact ⟨fun cut => noReduction cut.2,fun cut => noReduction cut.2,fun cut => noReduction cut.2⟩

abbrev fullEntry : Entry := ⟨0,.attack,payload attack⟩
abbrev secondCapture : Capture := ⟨1,.attack,.record⟩
abbrev secondEntry : Entry := ⟨1,.attack,[.origin .external]⟩
abbrev duplicateUse : Use := ⟨.attack,.record,.analysis,.failed .ambiguousRecord,
  [(.record,fullEntry),(.record,secondEntry)],[actual .record,secondCapture]⟩
def duplicateState : Machine :=
  evaluate .head (some environment) (request (.analyze .attack .record))
    (evaluate .head (some environment) (request (.capture .attack .record)) (captureOnly .preserve))
theorem duplicate_key_failure_is_not_caused_by_one_truncated_record :
    duplicateState.failure = some .ambiguousRecord ∧
    ¬ InformationLossOrOmission (lossModel environment duplicateState) () := by
  refine ⟨rfl,?_⟩
  apply unsuccessful_repairs_exclude_loss
  rintro ⟨captured,originalUse⟩ use ⟨sameUse,present,before,_,_,_,_⟩ datum known
  change use = originalUse at sameUse
  subst originalUse
  change use ∈ [duplicateUse] at present
  have same := List.mem_singleton.mp present
  subst use
  change captured ∈ [actual .record,secondCapture] at before
  simp only [List.mem_cons,List.not_mem_nil,or_false] at before
  rcases before with rfl | rfl <;>
    change Except.ok attack = Except.ok datum at known <;>
    have same := Except.ok.inj known <;>
    subst datum <;>
    change Except.error Failure.ambiguousRecord ≠ Except.ok (Outcome.analysis Origin.external Nature.executable) <;>
    intro impossible <;> cases impossible

theorem repair_only_the_consumed_occurrence_restores_reference :
    readFrom .attack .record .decision badDecision.observed = .ok (.decision true) ∧
    readFrom .attack .record .decision (repair (actual .record) attack badDecision.observed) = .ok (.decision false) ∧
    readFrom .attack .record .analysis (repair (actual .record) attack []) = .ok (.analysis .external .executable) := ⟨rfl,rfl,rfl⟩

theorem forged_consumer_outcome_cannot_establish_recording_causality :
    let forged : Use := ⟨.attack,.record,.decision,.decision true,[(.record,fullEntry)],[actual .record]⟩
    let state := { captureOnly .preserve with uses := [forged] }
    ¬ InformationLossOrOmission (lossModel environment state) () := by
  apply correct_uses_exclude_221
  rintro ⟨captured,originalUse⟩ use ⟨sameUse,present,_,_,_,_,computed⟩
  change use = originalUse at sameUse
  subst originalUse
  change use ∈ [⟨.attack,.record,.decision,.decision true,[(.record,fullEntry)],[actual .record]⟩] at present
  have same := List.mem_singleton.mp present
  subst use
  change Outcome.decision true = Outcome.decision false at computed
  cases computed

theorem later_capture_cannot_explain_an_earlier_consumer_outcome :
    let early := { badDecision with before := [] }
    let state := { captureOnly .corrupt with uses := [early] }
    ¬ InformationLossOrOmission (lossModel environment state) () := by
  apply correct_uses_exclude_221
  rintro ⟨captured,originalUse⟩ use ⟨sameUse,present,before,_,_,_,_⟩
  change use = originalUse at sameUse
  subst originalUse
  change use ∈ [{ badDecision with before := [] }] at present
  have same := List.mem_singleton.mp present
  subst use
  change captured ∈ [] at before
  cases before

end CWE.SecurityInformationExamples
