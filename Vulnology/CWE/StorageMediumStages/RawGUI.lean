import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def rawGUI_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [], passwords := Option.some [] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[{ address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] }]⟩
theorem rawGUI_prepare : prepare CWE.StorageMediumExamples.rawGUI = .ok rawGUI_prepared := rfl
def rawGUI_machine_0 : Machine := {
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
theorem rawGUI_initialize : initializeStorage CWE.StorageMediumExamples.rawGUI.context rawGUI_prepared.allocations rawGUI_prepared.machine = .ok () rawGUI_machine_0 := rfl
def rawGUI_command_0 : Command := CWE.StorageMediumRuntime.Command.bindWidget 5
  { address := 0, lifetime := 1,
    view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 }, cast := Option.none }
  Bool.true
def rawGUI_machine_1 : Machine := {
  world :=
    { version := 2,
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
      registries := Option.some [],
      widgets :=
        Option.some
          [{ id := 5,
              pointer :=
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none },
              masked := Bool.true }],
      passwords := Option.some [] },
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
          { version := 2,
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
            registries := Option.some [],
            widgets :=
              Option.some
                [{ id := 5,
                    pointer :=
                      { address := 0, lifetime := 1,
                        view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                        cast := Option.none },
                    masked := Bool.true }],
            passwords := Option.some [] },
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.allocated,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.widgetBound,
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
            (CWE.StorageMediumRuntime.Command.bindWidget 5
              { address := 0, lifetime := 1,
                view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                cast := Option.none }
              Bool.true),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.bindWidget 5
              { address := 0, lifetime := 1,
                view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                cast := Option.none }
              Bool.true),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem rawGUI_step_0 : framed (.command 0) (.command rawGUI_command_0) (perform CWE.StorageMediumExamples.rawGUI.context rawGUI_command_0) rawGUI_machine_0 = .ok () rawGUI_machine_1 := rfl
def rawGUI_command_1 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
  (CWE.StorageMediumRuntime.Site.memory
    { address := 0, lifetime := 1,
      view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 }, cast := Option.none })
def rawGUI_machine_2 : Machine := {
  world :=
    { version := 2,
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
      registries := Option.some [],
      widgets :=
        Option.some
          [{ id := 5,
              pointer :=
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none },
              masked := Bool.true }],
      passwords := Option.some [] },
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
          { version := 2,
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
            registries := Option.some [],
            widgets :=
              Option.some
                [{ id := 5,
                    pointer :=
                      { address := 0, lifetime := 1,
                        view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                        cast := Option.none },
                    masked := Bool.true }],
            passwords := Option.some [] },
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 2,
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
            registries := Option.some [],
            widgets :=
              Option.some
                [{ id := 5,
                    pointer :=
                      { address := 0, lifetime := 1,
                        view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                        cast := Option.none },
                    masked := Bool.true }],
            passwords := Option.some [] },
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.gui,
        storage :=
          {
            snapshot :=
              { version := 2,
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
                registries := Option.some [],
                widgets :=
                  Option.some
                    [{ id := 5,
                        pointer :=
                          { address := 0, lifetime := 1,
                            view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                            cast := Option.none },
                        masked := Bool.true }],
                passwords := Option.some [] },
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
            resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 700,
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
      CWE.StorageMediumRuntime.Event.widgetBound,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.gui,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1)],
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
            (CWE.StorageMediumRuntime.Command.bindWidget 5
              { address := 0, lifetime := 1,
                view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                cast := Option.none }
              Bool.true),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.bindWidget 5
              { address := 0, lifetime := 1,
                view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                cast := Option.none }
              Bool.true),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem rawGUI_step_1 : framed (.command 1) (.command rawGUI_command_1) (perform CWE.StorageMediumExamples.rawGUI.context rawGUI_command_1) rawGUI_machine_1 = .ok () rawGUI_machine_2 := rfl
theorem rawGUI_commands : CWE.StorageMediumExamples.rawGUI.commands = [rawGUI_command_0,rawGUI_command_1] := rfl
theorem rawGUI_run : run CWE.StorageMediumExamples.rawGUI.context CWE.StorageMediumExamples.rawGUI.commands rawGUI_machine_0 = .ok () rawGUI_machine_2 := by
  rw [rawGUI_commands]
  change runIndexed CWE.StorageMediumExamples.rawGUI.context [(rawGUI_command_0,0),(rawGUI_command_1,1)] rawGUI_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ rawGUI_step_0
  apply runIndexed_success _ _ _ _ _ _ _ rawGUI_step_1
  exact runIndexed_nil _ _
def rawGUI_value : Evaluation := finishEvaluation CWE.StorageMediumExamples.rawGUI rawGUI_prepared.allocations (.ok () rawGUI_machine_2)
theorem rawGUI_evaluate : evaluate CWE.StorageMediumExamples.rawGUI = rawGUI_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumExamples.rawGUI.context rawGUI_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumExamples.rawGUI.context CWE.StorageMediumExamples.rawGUI.commands) rawGUI_prepared.machine = .ok () rawGUI_machine_2 := by
    unfold EStateM.bind
    rw [rawGUI_initialize]
    exact rawGUI_run
  exact evaluate_prepared_execution _ _ _ rawGUI_prepare execution

end CWE.StorageMediumStages
