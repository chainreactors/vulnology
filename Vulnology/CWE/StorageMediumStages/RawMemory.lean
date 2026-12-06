import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def rawMemory_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [], passwords := Option.some [] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[{ address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] }]⟩
theorem rawMemory_prepare : prepare CWE.StorageMediumExamples.rawMemory = .ok rawMemory_prepared := rfl
def rawMemory_machine_0 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 1,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation }],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated }] },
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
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
      CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage],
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
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem rawMemory_initialize : initializeStorage CWE.StorageMediumExamples.rawMemory.context rawMemory_prepared.allocations rawMemory_prepared.machine = .ok () rawMemory_machine_0 := rfl
def rawMemory_command_0 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.memory
  (CWE.StorageMediumRuntime.Site.memory
    { address := 0, lifetime := 1,
      view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 }, cast := Option.none })
def rawMemory_machine_1 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 1,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation }],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated }] },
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.memory,
        storage :=
          {
            snapshot :=
              { version := 1,
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
                filePaths := [],
                heap :=
                  { nextLifetime := 2, nextOccurrence := 1,
                    resources :=
                      [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                          layout := 1, words := [700], origin := 0,
                          originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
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
                    (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7),
                    (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                    (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
            site :=
              CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none },
            resource := { version := 1, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
            carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.allocated,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.memory,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0)],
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
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.memory
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.memory
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem rawMemory_step_0 : framed (.command 0) (.command rawMemory_command_0) (perform CWE.StorageMediumExamples.rawMemory.context rawMemory_command_0) rawMemory_machine_0 = .ok () rawMemory_machine_1 := rfl
theorem rawMemory_commands : CWE.StorageMediumExamples.rawMemory.commands = [rawMemory_command_0] := rfl
theorem rawMemory_run : run CWE.StorageMediumExamples.rawMemory.context CWE.StorageMediumExamples.rawMemory.commands rawMemory_machine_0 = .ok () rawMemory_machine_1 := by
  rw [rawMemory_commands]
  change runIndexed CWE.StorageMediumExamples.rawMemory.context [(rawMemory_command_0,0)] rawMemory_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ rawMemory_step_0
  exact runIndexed_nil _ _
def rawMemory_value : Evaluation := finishEvaluation CWE.StorageMediumExamples.rawMemory rawMemory_prepared.allocations (.ok () rawMemory_machine_1)
theorem rawMemory_evaluate : evaluate CWE.StorageMediumExamples.rawMemory = rawMemory_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumExamples.rawMemory.context rawMemory_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumExamples.rawMemory.context CWE.StorageMediumExamples.rawMemory.commands) rawMemory_prepared.machine = .ok () rawMemory_machine_1 := by
    unfold EStateM.bind
    rw [rawMemory_initialize]
    exact rawMemory_run
  exact evaluate_prepared_execution _ _ _ rawMemory_prepare execution

end CWE.StorageMediumStages
