import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def widgetRemove_prepared : Prepared := ⟨{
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
theorem widgetRemove_prepare : prepare CWE.StorageMediumRuntimeExamples.widgetRemove = .ok widgetRemove_prepared := rfl
def widgetRemove_machine_0 : Machine := {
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
theorem widgetRemove_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.widgetRemove.context widgetRemove_prepared.allocations widgetRemove_prepared.machine = .ok () widgetRemove_machine_0 := rfl
def widgetRemove_command_0 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
  (CWE.StorageMediumRuntime.Site.memory
    { address := 0, lifetime := 1,
      view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 }, cast := Option.none })
def widgetRemove_machine_1 : Machine := {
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.gui,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.gui,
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem widgetRemove_step_0 : framed (.command 0) (.command widgetRemove_command_0) (perform CWE.StorageMediumRuntimeExamples.widgetRemove.context widgetRemove_command_0) widgetRemove_machine_0 = .ok () widgetRemove_machine_1 := rfl
def widgetRemove_command_1 : Command := CWE.StorageMediumRuntime.Command.widgetRemove 5
def widgetRemove_machine_2 : Machine := {
  world :=
    { version := 2,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 2,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
                live := Bool.false }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation },
              CWE.TypedResourceProtocol.EventRecord.release 1 1],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated },
              { occurrence := 1, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.released }] },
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.gui,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.gui,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.widgetRemoved,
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetRemove 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetRemove 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem widgetRemove_step_1 : framed (.command 1) (.command widgetRemove_command_1) (perform CWE.StorageMediumRuntimeExamples.widgetRemove.context widgetRemove_command_1) widgetRemove_machine_1 = .ok () widgetRemove_machine_2 := rfl
def widgetRemove_command_2 : Command := CWE.StorageMediumRuntime.Command.widgetGet 5
def widgetRemove_machine_3 : Machine := {
  world :=
    { version := 2,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [],
      heap :=
        { nextLifetime := 2, nextOccurrence := 2,
          resources :=
            [{ lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := 1,
                words := [700], origin := 0, originKind := CWE.TypedResourceOriginKind.allocation,
                live := Bool.false }],
          events :=
            [CWE.TypedResourceProtocol.EventRecord.origin
                { occurrence := 0, lifetime := 1, address := 0, type := CWE.TypedResourceProtocol.TypeTag.structure 1,
                  layout := 1, kind := CWE.TypedResourceOriginKind.allocation },
              CWE.TypedResourceProtocol.EventRecord.release 1 1],
          audit :=
            [{ occurrence := 0, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.originated },
              { occurrence := 1, lifetime := Option.some 1,
                outcome := CWE.TypedResourceProtocol.AuditOutcome.released }] },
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.gui,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.gui,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.widgetRemoved,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2)],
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.gui
              (CWE.StorageMediumRuntime.Site.memory
                { address := 0, lifetime := 1,
                  view := { type := CWE.TypedResourceProtocol.TypeTag.structure 1, layout := Option.some 1 },
                  cast := Option.none })),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetRemove 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetRemove 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetGet 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.widgetGet 5),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.failed CWE.StorageMediumRuntime.Failure.unknownWidget }],
  failureAt := Option.some (CWE.StorageMediumRuntime.Position.command 2) }
theorem widgetRemove_step_2 : framed (.command 2) (.command widgetRemove_command_2) (perform CWE.StorageMediumRuntimeExamples.widgetRemove.context widgetRemove_command_2) widgetRemove_machine_2 = .error (CWE.StorageMediumRuntime.Failure.unknownWidget) widgetRemove_machine_3 := rfl
theorem widgetRemove_commands : CWE.StorageMediumRuntimeExamples.widgetRemove.commands = [widgetRemove_command_0,widgetRemove_command_1,widgetRemove_command_2] := rfl
theorem widgetRemove_run : run CWE.StorageMediumRuntimeExamples.widgetRemove.context CWE.StorageMediumRuntimeExamples.widgetRemove.commands widgetRemove_machine_0 = .error (CWE.StorageMediumRuntime.Failure.unknownWidget) widgetRemove_machine_3 := by
  rw [widgetRemove_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.widgetRemove.context [(widgetRemove_command_0,0),(widgetRemove_command_1,1),(widgetRemove_command_2,2)] widgetRemove_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ widgetRemove_step_0
  apply runIndexed_success _ _ _ _ _ _ _ widgetRemove_step_1
  exact runIndexed_failure _ _ _ _ _ _ _ widgetRemove_step_2
def widgetRemove_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.widgetRemove widgetRemove_prepared.allocations (.error (CWE.StorageMediumRuntime.Failure.unknownWidget) widgetRemove_machine_3)
theorem widgetRemove_evaluate : evaluate CWE.StorageMediumRuntimeExamples.widgetRemove = widgetRemove_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.widgetRemove.context widgetRemove_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.widgetRemove.context CWE.StorageMediumRuntimeExamples.widgetRemove.commands) widgetRemove_prepared.machine = .error (CWE.StorageMediumRuntime.Failure.unknownWidget) widgetRemove_machine_3 := by
    unfold EStateM.bind
    rw [widgetRemove_initialize]
    exact widgetRemove_run
  exact evaluate_prepared_execution _ _ _ widgetRemove_prepare execution

end CWE.StorageMediumStages
