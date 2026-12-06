import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def allocationFailure_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [], passwords := Option.some [] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[{ address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] },
  { address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [900] },
  { address := 1, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [701] }]⟩
theorem allocationFailure_prepare : prepare CWE.StorageMediumRuntimeExamples.allocationFailure = .ok allocationFailure_prepared := rfl
def allocationFailure_machine_0 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 2,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation }],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated },
              { occurrence := 1, lifetime := Option.none,
                outcome :=
                  CWE.TypedResourceProtocol.AuditOutcome.error CWE.TypedResourceProtocol.Failure.addressInUse }] },
      registries := Option.some [], widgets := Option.some [], passwords := Option.some [] },
  storage :=
    [{
        snapshot :=
          { version := 1,
            store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
            filePaths := [],
            heap :=
              { nextLifetime := 2, nextOccurrence := 1,
                resources :=
                  [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                      words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
                      live := Bool.true }],
                events :=
                  [CWE.TypedResourceProtocol.EventRecord.origin
                      { occurrence := 0, lifetime := 1, address := 0,
                        type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                        kind := CWE.TypedResourceOriginKind.allocation }],
                audit :=
                  [{ occurrence := 0, lifetime := Option.some 1,
                      outcome := CWE.TypedResourceProtocol.AuditOutcome.originated }] },
            registries := Option.some [], widgets := Option.some [], passwords := Option.some [] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site :=
          CWE.StorageMediumRuntime.Site.memory
            { address := 0, lifetime := 1,
              view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
              cast := Option.none },
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.allocated,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 1)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.allocation 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.allocation
            { address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] },
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.allocation 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.allocation
            { address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] },
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.allocation 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.allocation
            { address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [900] },
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.allocation 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.allocation
            { address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [900] },
        outcome :=
          CWE.StorageMediumRuntime.AttemptOutcome.failed
            (CWE.StorageMediumRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.addressInUse) }],
  failureAt := Option.some (CWE.StorageMediumRuntime.Position.allocation 1) }
theorem allocationFailure_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.allocationFailure.context allocationFailure_prepared.allocations allocationFailure_prepared.machine = .error (CWE.StorageMediumRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.addressInUse) allocationFailure_machine_0 := rfl
def allocationFailure_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.allocationFailure allocationFailure_prepared.allocations (.error (CWE.StorageMediumRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.addressInUse) allocationFailure_machine_0)
theorem allocationFailure_evaluate : evaluate CWE.StorageMediumRuntimeExamples.allocationFailure = allocationFailure_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.allocationFailure.context allocationFailure_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.allocationFailure.context CWE.StorageMediumRuntimeExamples.allocationFailure.commands) allocationFailure_prepared.machine = .error (CWE.StorageMediumRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.addressInUse) allocationFailure_machine_0 := by
    unfold EStateM.bind
    rw [allocationFailure_initialize]
  exact evaluate_prepared_execution _ _ _ allocationFailure_prepare execution

end CWE.StorageMediumStages
