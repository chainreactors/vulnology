/-! Independent test-only source mutants. Each changes observable execution,
typed values or audit. Counterexamples establish a real difference; failed
compilation is never counted as a semantic rejection. No FS/State/run loop is
copied. These definitions are not proposed production profile sources. -/
namespace CWE.PasswordConfigurationSourceMutants

open PasswordConfigurationRuntime PasswordConfigurationRuntimeExamples

def rejectAll (request : Request) : Evaluation request :=
  let original := evaluate request
  ⟨original.runtime,.error .unknownField⟩

def eraseOriginalError (request : Request) : Evaluation request :=
  let original := StorageMediumRuntime.evaluate request.original
  let runtime := {original with error := none,continuation := .complete}
  ⟨runtime,inspectRaw request runtime⟩

def discardCommandEffects (request : Request) : Evaluation request :=
  let runtime := StorageMediumRuntime.evaluate {request.original with commands := []}
  ⟨runtime,inspectRaw request runtime⟩

def erasePriorAudit (request : Request) (_history : List Audit) : Evaluation request × List Audit :=
  execute evaluate request []

/-- A test-only adversarial binder retains an actual captured record but
omits occurrence/version/site/slot correlation. The two additional controls
explicitly ignore the selected index or borrow another field's metadata. -/
private def uncorrelatedBinding (request : Request) (storageIndex : Nat) (borrowField : Bool) : Evaluation request :=
  let runtime := StorageMediumRuntime.evaluate request.original
  let observation : Except Failure (CoreOutcome request runtime) := do
    match evaluated : runtime.state with
    | .error _ => throw .runtimeUnavailable
    | .ok state =>
        if present : storageIndex < state.storage.length then
          let storage := state.storage[storageIndex]
          let fields ← CheckedInput.require .unknownFields request.fields
          let field ← if borrowField then
              (CheckedInput.require Failure.unknownField fields[0]?).map fun other => {other with key := request.field}
            else CheckedInput.lookupUnique .unknownField .ambiguousField request.field (fields.map fun field => (field.key,field))
          if selected : field.key = request.field then
            let bound : BoundField request runtime := ⟨state,evaluated,storage,List.getElem_mem present,field,selected⟩
            match configuration : field.configuration with
            | none => throw .unknownConfigurationRole
            | some false => pure (.notConfiguration bound configuration)
            | some true =>
                match password : field.password with
                | none => throw .unknownPasswordRole
                | some false => pure (.notPassword bound configuration password)
                | some true =>
                    match fieldIdentity : field.value with
                    | .knownAbsent => throw .knownAbsentValue
                    | .externalReference => throw .unresolvedExternalValue
                    | .present identity =>
                        if carried : DataProtectionProtocol.carries storage.carrier identity then
                          pure (.configured ⟨bound,configuration,password,identity,fieldIdentity,carried⟩)
                        else throw .informationMismatch
          else throw .unknownField
        else throw .unknownStorage
  ⟨runtime,observation⟩

def omitBindingCorrelation (request : Request) := uncorrelatedBinding request request.storage false
def ignoreStorageSelection (request : Request) := uncorrelatedBinding request 0 false
def borrowAnotherField (request : Request) := uncorrelatedBinding request request.storage true

def clearFallbackAfterProtectionError (request : Request) : Evaluation request :=
  let attempted := StorageMediumRuntime.evaluate request.original
  let runtime := match attempted.error,request.original.commands with
    | some (.operation .unknownCarrier),[.write site [.idealSealed _ information]] =>
        StorageMediumRuntime.evaluate {request.original with commands := [.write site [.clear information]]}
    | _,_ => attempted
  ⟨runtime,inspectRaw request runtime⟩

private def replaceError {Value} {request evaluation} (_actual : Admitted request evaluation)
    (inspection : Inspection) (reason : Failure) (replacement : Except Failure Value)
    (observed : Except Failure Value × List ViewAudit) (history : List ViewAudit) :
    Except Failure Value × List ViewAudit :=
  match observed.1 with
  | .error actualReason =>
      if actualReason = reason then recordView inspection request.original.occurrence replacement history else observed
  | .ok _ => observed

def missingBytesAsEmpty {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unknownValues (.ok ⟨actual.value,[]⟩) (bytesResponse actual history) history

def unsupportedCodecAsOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unsupportedEncoding ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def unknownEncodingAsOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .unknownEncoding ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def inconsistentLedgerAsFirst {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  let firstValue := do
    let entries ← CheckedInput.require Failure.unknownValues request.values
    let entry ← CheckedInput.require Failure.unknownValue (entries.find? fun entry => entry.value.id == actual.value)
    pure entry.value
  replaceError actual .bytes .inconsistentValueIdentity firstValue (bytesResponse actual history) history

def uncheckedOctets {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .bytes .invalidOctet ((selectedValueEntry actual).map ValueEntry.value)
    (bytesResponse actual history) history

def unknownFrameworkAsOther {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  replaceError actual .frameworks .unknownFramework (.ok ⟨false,false⟩) (frameworksResponse actual history) history

def otherFrameworkAsJ2EE {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure FrameworkRoles × List ViewAudit :=
  let observed := frameworksResponse actual history
  match observed.1 with
  | .ok roles =>
      if roles = ⟨false,false⟩ then
        recordView .frameworks request.original.occurrence (.ok ⟨false,true⟩) history
      else observed
  | .error _ => observed

def unknownKnowledgeAsIgnorant {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :=
  let replacement := do
    let actors ← CheckedInput.require Failure.unknownActors request.original.context.actors
    pure (actors.map fun actor => (actor,false))
  replaceError actual .readers .unknownKnowledge replacement (readersResponse actual history) history

def bytesWithoutAudit {request evaluation} (actual : Admitted request evaluation) (history : List ViewAudit) :
    Except Failure PasswordValue × List ViewAudit :=
  ((bytesResponse actual history).1,history)

def writtenThenFailed : Request := {existing with original := {existing.original with
  context := {context with writable := [([10],true)]}
  commands := [.write (.file [10]) [.clear 0],.check .file (.file [10])]}}

def knownOther : Request := {existing with fields := some [
  ⟨existing.field,some true,some true,.present 7,some ⟨false,false⟩,none⟩]}
def knownOtherActual : Admitted knownOther (evaluate knownOther) := 
  Fixture.admittedClear none none (some ⟨false,false⟩) none none

def conflictingLedger : Request := {existing with values := some [
  ⟨⟨7,[]⟩,some .rawOctets⟩,⟨⟨7,[65]⟩,some .rawOctets⟩]}
def conflictingLedgerActual : Admitted conflictingLedger (evaluate conflictingLedger) := 
  Fixture.admittedClear none none none none
    (some [⟨⟨7,[]⟩,some .rawOctets⟩,⟨⟨7,[65]⟩,some .rawOctets⟩])

def atField (key : FieldKey) : Request := {existing with
  field := key
  fields := some [⟨key,some true,some true,.present 7,none,none⟩]}
def wrongOccurrence := atField {existing.field with occurrence := 701}
def wrongVersion := atField {existing.field with version := 1}
def wrongPath := atField {existing.field with canonicalPath := [99]}
def wrongNode := atField {existing.field with node := 2}
def wrongSlot : Request := {atField {existing.field with slot := 1} with original :=
  {existing.original with store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data [700,0]⟩]}}
def unknownField : Request := {existing with field := {existing.field with field := 999}}
def unknownStorage : Request := {existing with storage := 999}

def protectionFailure : Request := {atField {existing.field with version := 1} with original := {existing.original with
  context := {context with codec := ⟨[(700,.clear 7)]⟩,writable := [([10],true)]}
  store := some [⟨0,none,0,.directory⟩,⟨1,some 0,10,.data []⟩]
  commands := [.write (.file [10]) [.idealSealed 50 7]]}}

def priorCoreAudit : List Audit := (execute evaluate existing []).2
def priorViewAudit : List ViewAudit := (observeBytes existingActual []).2

/-! Test-only shared data candidates. Every complete original prepare,
initial-capture, command, run and evaluation equation remains a proof goal.
No evaluator, command loop, failure selector or generated axiom is supplied. -/
section OriginalStorageStages
open StorageMediumRuntime

private def stageDirectory : FileInformationRuntime.Node := Fixture.directory

private def stageFile : FileInformationRuntime.Node := Fixture.file 700

private def stageWorld : World := Fixture.world 700

private def writtenPrepared : Prepared := Fixture.prepared 700

private def originalCapture : Storage := Fixture.capture 700 (.clear 7)

private def writtenInitial : Machine := Fixture.initial 700 (.clear 7)

private theorem written_prepare : prepare writtenThenFailed.original = .ok writtenPrepared := rfl
private theorem written_initialize :
    initializeStorage writtenThenFailed.original.context writtenPrepared.allocations writtenPrepared.machine =
      .ok () writtenInitial := rfl

private def writtenCommand : Command := .write (.file [10]) [.clear 0]
private def failingCheck : Command := .check .file (.file [10])
private def writtenWorld : World := {stageWorld with
  version := 1
  store := [stageDirectory,{stageFile with body := .data [0]}] }
private def writtenCapture : Storage :=
  ⟨writtenWorld,context.codec,.file [10],⟨1,.file 1⟩,0,.clear 0⟩
private def writtenAfterWrite : Machine := Fixture.stored writtenInitial writtenWorld writtenCapture writtenCommand

private def writtenAfterFailure : Machine := Fixture.checkFailed writtenAfterWrite writtenCapture 1

private theorem written_step :
    framed (.command 0) (.command writtenCommand)
      (perform writtenThenFailed.original.context writtenCommand) writtenInitial =
      .ok () writtenAfterWrite := rfl
private theorem check_step :
    framed (.command 1) (.command failingCheck)
      (perform writtenThenFailed.original.context failingCheck) writtenAfterWrite =
      .error .unknownSensitivity writtenAfterFailure := rfl
private theorem written_commands :
    writtenThenFailed.original.commands = [writtenCommand,failingCheck] := rfl
private theorem written_run :
    run writtenThenFailed.original.context writtenThenFailed.original.commands writtenInitial =
      .error .unknownSensitivity writtenAfterFailure := by
  rw [written_commands]
  change runIndexed writtenThenFailed.original.context
    [(writtenCommand,0),(failingCheck,1)] writtenInitial = _
  apply runIndexed_success _ _ _ _ _ _ _ written_step
  exact runIndexed_failure _ _ _ _ _ _ _ check_step
private def writtenValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation writtenThenFailed.original writtenPrepared.allocations
    (.error .unknownSensitivity writtenAfterFailure)
private theorem written_evaluate :
    StorageMediumRuntime.evaluate writtenThenFailed.original = writtenValue := 
  Fixture.after_initialize _ _ _ _ written_prepare written_initialize written_run

private def discardedRequest : StorageMediumRuntime.Request :=
  {writtenThenFailed.original with commands := []}
private theorem discarded_prepare : prepare discardedRequest = .ok writtenPrepared := rfl
private def discardedValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation discardedRequest writtenPrepared.allocations (.ok () writtenInitial)
private theorem discarded_evaluate :
    StorageMediumRuntime.evaluate discardedRequest = discardedValue := 
  Fixture.after_initialize _ _ _ _ discarded_prepare
    (show initializeStorage discardedRequest.context writtenPrepared.allocations writtenPrepared.machine =
      .ok () writtenInitial from written_initialize) (runIndexed_nil _ _)

private def protectionWorld : World := {stageWorld with
  store := [stageDirectory,{stageFile with body := .data []}] }
private def protectionPrepared : Prepared := ⟨machineAt protectionWorld,[]⟩
private def protectionInitial : Machine := {protectionPrepared.machine with
  trace := writtenInitial.trace
  frames := writtenInitial.frames }
private def protectionCommand : Command := .write (.file [10]) [.idealSealed 50 7]
private def protectionAfterFailure : Machine := {protectionInitial with
  trace := protectionInitial.trace ++ [.started (.command 0)]
  frames := protectionInitial.frames ++ [⟨.command 0,.command protectionCommand,.started⟩,
    ⟨.command 0,.command protectionCommand,.failed (.operation .unknownCarrier)⟩]
  failureAt := some (.command 0) }

private theorem protection_prepare :
    prepare protectionFailure.original = .ok protectionPrepared := rfl
private theorem protection_initialize :
    initializeStorage protectionFailure.original.context protectionPrepared.allocations protectionPrepared.machine =
      .ok () protectionInitial := rfl
private theorem protection_step :
    framed (.command 0) (.command protectionCommand)
      (perform protectionFailure.original.context protectionCommand) protectionInitial =
      .error (.operation .unknownCarrier) protectionAfterFailure := rfl
private theorem protection_commands : protectionFailure.original.commands = [protectionCommand] := rfl
private theorem protection_run :
    run protectionFailure.original.context protectionFailure.original.commands protectionInitial =
      .error (.operation .unknownCarrier) protectionAfterFailure := by
  rw [protection_commands]
  change runIndexed protectionFailure.original.context [(protectionCommand,0)] protectionInitial = _
  exact runIndexed_failure _ _ _ _ _ _ _ protection_step
private def protectionValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation protectionFailure.original protectionPrepared.allocations
    (.error (.operation .unknownCarrier) protectionAfterFailure)
private theorem protection_evaluate :
    StorageMediumRuntime.evaluate protectionFailure.original = protectionValue := 
  Fixture.after_initialize _ _ _ _ protection_prepare protection_initialize protection_run

private def clearCommand : Command := .write (.file [10]) [.clear 7]
private def clearRequest : StorageMediumRuntime.Request :=
  {protectionFailure.original with commands := [clearCommand]}
private def clearWorld : World := {protectionWorld with version := 1,store := stageWorld.store}
private def clearCapture : Storage :=
  ⟨clearWorld,protectionFailure.original.context.codec,.file [10],⟨1,.file 1⟩,700,.clear 7⟩
private def clearAfterWrite : Machine := Fixture.stored protectionInitial clearWorld clearCapture clearCommand

private theorem clear_prepare : prepare clearRequest = .ok protectionPrepared := rfl
private theorem clear_initialize :
    initializeStorage clearRequest.context protectionPrepared.allocations protectionPrepared.machine =
      .ok () protectionInitial := protection_initialize
private theorem clear_step :
    framed (.command 0) (.command clearCommand) (perform clearRequest.context clearCommand) protectionInitial =
      .ok () clearAfterWrite := rfl
private theorem clear_run : run clearRequest.context clearRequest.commands protectionInitial =
    .ok () clearAfterWrite := by
  change runIndexed clearRequest.context [(clearCommand,0)] protectionInitial = _
  apply runIndexed_success _ _ _ _ _ _ _ clear_step
  exact runIndexed_nil _ _
private def clearValue : StorageMediumRuntime.Evaluation :=
  finishEvaluation clearRequest protectionPrepared.allocations (.ok () clearAfterWrite)
private theorem clear_evaluate : StorageMediumRuntime.evaluate clearRequest = clearValue := 
  Fixture.after_initialize _ _ _ _ clear_prepare clear_initialize clear_run

end OriginalStorageStages

theorem reject_all_has_a_real_legal_counterexample :
    (summarize (rejectAll existing)).observation = .error .unknownField ∧
    (summarize (evaluate existing)).observation = .admitted ∧ BindingComplete (evaluate existing) :=
  ⟨rfl,rfl,legitimate_binding_really_completes⟩

theorem erase_error_changes_original_typed_outcome :
    (eraseOriginalError partialRequest).runtime.error = none ∧
    (eraseOriginalError partialRequest).runtime.continuation = .complete ∧
    (evaluate partialRequest).runtime.error = some .unknownSensitivity ∧
    (evaluate partialRequest).runtime.continuation = .commandStopped 0 [.remove (.file [10])] := ⟨rfl,rfl,rfl,rfl⟩

theorem erased_effects_change_the_actual_world :
    ((evaluate writtenThenFailed).runtime.state.toOption.map fun state => state.world.version) = some 1 ∧
    ((discardCommandEffects writtenThenFailed).runtime.state.toOption.map fun state => state.world.version) = some 0 := by
  constructor
  · change (StorageMediumRuntime.evaluate writtenThenFailed.original).state.toOption.map
      (fun state => state.world.version) = some 1
    rw [written_evaluate]
    rfl
  · change (StorageMediumRuntime.evaluate discardedRequest).state.toOption.map
      (fun state => state.world.version) = some 0
    rw [discarded_evaluate]
    rfl

theorem erased_history_is_observably_shorter :
    (erasePriorAudit existing priorCoreAudit).2.length = 1 ∧
    (execute evaluate existing priorCoreAudit).2.length = 2 := ⟨rfl,rfl⟩

theorem another_occurrence_is_not_the_original_boundary :
    (summarize (evaluate wrongOccurrence)).observation = .error .occurrenceMismatch ∧
    (summarize (omitBindingCorrelation wrongOccurrence)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_version_is_not_the_original_snapshot :
    (summarize (evaluate wrongVersion)).observation = .error .versionMismatch ∧
    (summarize (omitBindingCorrelation wrongVersion)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_path_is_not_the_selected_file :
    (summarize (evaluate wrongPath)).observation = .error .siteMismatch ∧
    (summarize (omitBindingCorrelation wrongPath)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_node_is_not_the_selected_resource :
    (summarize (evaluate wrongNode)).observation = .error .resourceMismatch ∧
    (summarize (omitBindingCorrelation wrongNode)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_slot_cannot_supply_the_same_password_field :
    (summarize (evaluate wrongSlot)).observation = .error .handleMismatch ∧
    (summarize (omitBindingCorrelation wrongSlot)).observation = .admitted := ⟨rfl,rfl⟩

theorem another_field_cannot_supply_missing_role_metadata :
    (summarize (evaluate unknownField)).observation = .error .unknownField ∧
    (summarize (borrowAnotherField unknownField)).observation = .admitted := ⟨rfl,rfl⟩

theorem missing_storage_selection_does_not_fall_back_to_first_record :
    (summarize (evaluate unknownStorage)).observation = .error .unknownStorage ∧
    (summarize (ignoreStorageSelection unknownStorage)).observation = .admitted := ⟨rfl,rfl⟩

/-- Expose only the mutant runtime projection before computing its known branch. -/
private theorem clearFallback_runtime (request : Request) (site : StorageMediumRuntime.Site)
    (key information : Nat)
    (failed : (StorageMediumRuntime.evaluate request.original).error = some (.operation .unknownCarrier))
    (commands : request.original.commands = [.write site [.idealSealed key information]]) :
    (clearFallbackAfterProtectionError request).runtime =
      StorageMediumRuntime.evaluate {request.original with commands := [.write site [.clear information]]} := by
  change (match (StorageMediumRuntime.evaluate request.original).error,request.original.commands with
    | some (.operation .unknownCarrier),[.write location [.idealSealed _ value]] =>
        StorageMediumRuntime.evaluate {request.original with commands := [.write location [.clear value]]}
    | _,_ => StorageMediumRuntime.evaluate request.original) = _
  rw [failed,commands]

private def storageCarriers (runtime : StorageMediumRuntime.Evaluation) :
    Option (List StorageMediumRuntime.Carrier) :=
  runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier

private theorem storageCarriers_of_execution (actual expected : StorageMediumRuntime.Evaluation)
    (executed : actual = expected) (result : Option (List StorageMediumRuntime.Carrier))
    (projected : storageCarriers expected = result) : storageCarriers actual = result :=
  (congrArg storageCarriers executed).trans projected

theorem failed_protection_does_not_emit_a_clear_fallback :
    (evaluate protectionFailure).runtime.error = some (.operation .unknownCarrier) ∧
    ((evaluate protectionFailure).runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier) = some [] ∧
    (clearFallbackAfterProtectionError protectionFailure).runtime.error = none ∧
    ((clearFallbackAfterProtectionError protectionFailure).runtime.state.toOption.map fun state => state.storage.map StorageMediumRuntime.Storage.carrier) =
      some [.clear 7] := by
  have protectionError : (StorageMediumRuntime.evaluate protectionFailure.original).error =
      some (.operation .unknownCarrier) :=
    (congrArg StorageMediumRuntime.Evaluation.error protection_evaluate).trans rfl
  have fallbackRuntime : (clearFallbackAfterProtectionError protectionFailure).runtime = clearValue :=
    (clearFallback_runtime protectionFailure (.file [10]) 50 7 protectionError protection_commands).trans clear_evaluate
  have protectedEmpty : storageCarriers protectionValue = some [] := rfl
  have clearPresent : storageCarriers clearValue = some [.clear 7] := rfl
  have protectedCarriers := storageCarriers_of_execution _ _ protection_evaluate _ protectedEmpty
  have fallbackCarriers := storageCarriers_of_execution _ _ fallbackRuntime _ clearPresent
  have fallbackError := congrArg StorageMediumRuntime.Evaluation.error fallbackRuntime
  have clearNoError : clearValue.error = none := rfl
  exact ⟨protectionError,protectedCarriers,fallbackError.trans clearNoError,fallbackCarriers⟩

theorem missing_values_changes_error_to_present_empty :
    (bytesResponse existingActual []).1 = .error .unknownValues ∧
    (missingBytesAsEmpty existingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem unsupported_encoding_changes_error_to_raw_value :
    (bytesResponse unsupportedEncodingActual []).1 = .error .unsupportedEncoding ∧
    (unsupportedCodecAsOctets unsupportedEncodingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem unknown_encoding_is_not_an_approved_raw_codec :
    (bytesResponse unknownEncodingActual []).1 = .error .unknownEncoding ∧
    (unknownEncodingAsOctets unknownEncodingActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem conflicting_identity_cannot_choose_a_convenient_empty_value :
    (bytesResponse conflictingLedgerActual []).1 = .error .inconsistentValueIdentity ∧
    (inconsistentLedgerAsFirst conflictingLedgerActual []).1 = .ok ⟨7,[]⟩ := ⟨rfl,rfl⟩

theorem invalid_octet_changes_error_to_unchecked_value :
    (bytesResponse invalidOctetActual []).1 = .error .invalidOctet ∧
    (uncheckedOctets invalidOctetActual []).1 = .ok ⟨7,[256]⟩ := ⟨rfl,rfl⟩

theorem unknown_framework_changes_error_to_known_other :
    (frameworksResponse existingActual []).1 = .error .unknownFramework ∧
    (unknownFrameworkAsOther existingActual []).1 = .ok ⟨false,false⟩ := ⟨rfl,rfl⟩

theorem generic_platform_is_not_an_actual_j2ee_role :
    (frameworksResponse knownOtherActual []).1 = .ok ⟨false,false⟩ ∧
    (otherFrameworkAsJ2EE knownOtherActual []).1 = .ok ⟨false,true⟩ := ⟨rfl,rfl⟩

theorem unavailable_knowledge_is_not_known_ignorance :
    (readersResponse potentialReaderActual []).1 = .error .unknownKnowledge ∧
    (unknownKnowledgeAsIgnorant potentialReaderActual []).1 = .ok [(3,false)] := ⟨rfl,rfl⟩

theorem missing_error_audit_changes_full_view_history :
    (bytesResponse existingActual priorViewAudit).1 = .error .unknownValues ∧
    (bytesWithoutAudit existingActual priorViewAudit).1 = .error .unknownValues ∧
    (bytesResponse existingActual priorViewAudit).2.length = 2 ∧
    (bytesWithoutAudit existingActual priorViewAudit).2.length = 1 := ⟨rfl,rfl,rfl,rfl⟩

end CWE.PasswordConfigurationSourceMutants
