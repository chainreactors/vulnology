import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def widgetRewrite_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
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
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[{ address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1, words := [700] }]⟩
theorem widgetRewrite_prepare : prepare CWE.StorageMediumRuntimeExamples.widgetRewrite = .ok widgetRewrite_prepared := rfl
def widgetRewrite_machine_0 : Machine := {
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
theorem widgetRewrite_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.widgetRewrite.context widgetRewrite_prepared.allocations widgetRewrite_prepared.machine = .ok () widgetRewrite_machine_0 := rfl
def widgetRewrite_command_0 : Command := CWE.StorageMediumRuntime.Command.widgetSet 5 [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]
def widgetRewrite_machine_1 : Machine := {
  world :=
    { version := 2,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 1,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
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
                      words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.allocated,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.widgetStored,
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
            (CWE.StorageMediumRuntime.Command.widgetSet 5 [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.widgetSet 5 [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem widgetRewrite_step_0 : framed (.command 0) (.command widgetRewrite_command_0) (perform CWE.StorageMediumRuntimeExamples.widgetRewrite.context widgetRewrite_command_0) widgetRewrite_machine_0 = .ok () widgetRewrite_machine_1 := rfl
def widgetRewrite_command_1 : Command := CWE.StorageMediumRuntime.Command.widgetGet 5
def widgetRewrite_machine_2 : Machine := {
  world :=
    { version := 2,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 2,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation, live := Bool.true }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation },
              CWE.TypedResourceProtocol.EventRecord.access
                { occurrence := 1,
                  resource :=
                    { lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                      words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
                      live := Bool.true },
                  request :=
                    {
                      pointer :=
                        { address := 0, lifetime := 1,
                          view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                          cast := Option.none },
                      command := CWE.TypedResourceProtocol.Command.field 0 },
                  outcome := CWE.TypedResourceProtocol.ReadOutcome.value 900 }],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated },
              { occurrence := 1, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.accessed }] },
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
                      words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings :=
    [{
        snapshot :=
          { version := 2,
            store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
            filePaths := [],
            heap :=
              { nextLifetime := 2, nextOccurrence := 1,
                resources :=
                  [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                      words := [900], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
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
        actor := Option.none,
        site :=
          CWE.StorageMediumRuntime.Site.memory
            { address := 0, lifetime := 1,
              view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
              cast := Option.none },
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.memory 0 1 }, handles := [900],
        raw := CWE.StorageMediumRuntime.Raw.memory [900] }],
  recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.allocated,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.allocation 0),
      CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.widgetStored,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.widgetRead,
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
            (CWE.StorageMediumRuntime.Command.widgetSet 5 [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.widgetSet 5 [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetGet 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetGet 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem widgetRewrite_step_1 : framed (.command 1) (.command widgetRewrite_command_1) (perform CWE.StorageMediumRuntimeExamples.widgetRewrite.context widgetRewrite_command_1) widgetRewrite_machine_1 = .ok () widgetRewrite_machine_2 := rfl
theorem widgetRewrite_commands : CWE.StorageMediumRuntimeExamples.widgetRewrite.commands = [widgetRewrite_command_0,widgetRewrite_command_1] := rfl
theorem widgetRewrite_run : run CWE.StorageMediumRuntimeExamples.widgetRewrite.context CWE.StorageMediumRuntimeExamples.widgetRewrite.commands widgetRewrite_machine_0 = .ok () widgetRewrite_machine_2 := by
  rw [widgetRewrite_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.widgetRewrite.context [(widgetRewrite_command_0,0),(widgetRewrite_command_1,1)] widgetRewrite_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ widgetRewrite_step_0
  apply runIndexed_success _ _ _ _ _ _ _ widgetRewrite_step_1
  exact runIndexed_nil _ _
def widgetRewrite_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.widgetRewrite widgetRewrite_prepared.allocations (.ok () widgetRewrite_machine_2)
theorem widgetRewrite_evaluate : evaluate CWE.StorageMediumRuntimeExamples.widgetRewrite = widgetRewrite_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.widgetRewrite.context widgetRewrite_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.widgetRewrite.context CWE.StorageMediumRuntimeExamples.widgetRewrite.commands) widgetRewrite_prepared.machine = .ok () widgetRewrite_machine_2 := by
    unfold EStateM.bind
    rw [widgetRewrite_initialize]
    exact widgetRewrite_run
  exact evaluate_prepared_execution _ _ _ widgetRewrite_prepare execution

end CWE.StorageMediumStages
