import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def sealedRegistry_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[]⟩
theorem sealedRegistry_prepare : prepare CWE.StorageMediumExamples.sealedRegistry = .ok sealedRegistry_prepared := rfl
def sealedRegistry_machine_0 : Machine := {
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem sealedRegistry_initialize : initializeStorage CWE.StorageMediumExamples.sealedRegistry.context sealedRegistry_prepared.allocations sealedRegistry_prepared.machine = .ok () sealedRegistry_machine_0 := rfl
def sealedRegistry_command_0 : Command := CWE.StorageMediumRuntime.Command.bindRegistry 4 []
def sealedRegistry_machine_1 : Machine := {
  world :=
    { version := 1,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [], values := [] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.registryBound,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem sealedRegistry_step_0 : framed (.command 0) (.command sealedRegistry_command_0) (perform CWE.StorageMediumExamples.sealedRegistry.context sealedRegistry_command_0) sealedRegistry_machine_0 = .ok () sealedRegistry_machine_1 := rfl
def sealedRegistry_command_1 : Command := CWE.StorageMediumRuntime.Command.registrySet 4 [20] [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]
def sealedRegistry_machine_2 : Machine := {
  world :=
    { version := 2,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 2,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.registryBound,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.registryStored,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [20] [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [20] [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem sealedRegistry_step_1 : framed (.command 1) (.command sealedRegistry_command_1) (perform CWE.StorageMediumExamples.sealedRegistry.context sealedRegistry_command_1) sealedRegistry_machine_1 = .ok () sealedRegistry_machine_2 := rfl
def sealedRegistry_command_2 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry (CWE.StorageMediumRuntime.Site.file [10])
def sealedRegistry_machine_3 : Machine := {
  world :=
    { version := 2,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 2,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 },
      {
        snapshot :=
          { version := 2,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
            filePaths := [(1, [10])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
            passwords :=
              Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
        codec :=
          {
            entries :=
              [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7), (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
        site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.registry,
        storage :=
          {
            snapshot :=
              { version := 2,
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.data [900] }],
                filePaths := [(1, [10])],
                heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
                registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
                passwords :=
                  Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
            codec :=
              {
                entries :=
                  [(700, CWE.DataProtectionProtocol.Carrier.clear 7),
                    (800, CWE.DataProtectionProtocol.Carrier.publicEncoding 7),
                    (900, CWE.DataProtectionProtocol.Carrier.idealSealed 50 7),
                    (901, CWE.DataProtectionProtocol.Carrier.weakCipher 7),
                    (0, CWE.DataProtectionProtocol.Carrier.clear 0),
                    (701, CWE.DataProtectionProtocol.Carrier.clear 8)] },
            site := CWE.StorageMediumRuntime.Site.file [10],
            resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
            carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.registryBound,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.registryStored,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.registry,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 2)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 []),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [20] [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [20] [CWE.DataProtectionProtocol.Carrier.idealSealed 50 7]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem sealedRegistry_step_2 : framed (.command 2) (.command sealedRegistry_command_2) (perform CWE.StorageMediumExamples.sealedRegistry.context sealedRegistry_command_2) sealedRegistry_machine_2 = .ok () sealedRegistry_machine_3 := rfl
theorem sealedRegistry_commands : CWE.StorageMediumExamples.sealedRegistry.commands = [sealedRegistry_command_0,sealedRegistry_command_1,sealedRegistry_command_2] := rfl
theorem sealedRegistry_run : run CWE.StorageMediumExamples.sealedRegistry.context CWE.StorageMediumExamples.sealedRegistry.commands sealedRegistry_machine_0 = .ok () sealedRegistry_machine_3 := by
  rw [sealedRegistry_commands]
  change runIndexed CWE.StorageMediumExamples.sealedRegistry.context [(sealedRegistry_command_0,0),(sealedRegistry_command_1,1),(sealedRegistry_command_2,2)] sealedRegistry_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ sealedRegistry_step_0
  apply runIndexed_success _ _ _ _ _ _ _ sealedRegistry_step_1
  apply runIndexed_success _ _ _ _ _ _ _ sealedRegistry_step_2
  exact runIndexed_nil _ _
def sealedRegistry_value : Evaluation := finishEvaluation CWE.StorageMediumExamples.sealedRegistry sealedRegistry_prepared.allocations (.ok () sealedRegistry_machine_3)
theorem sealedRegistry_evaluate : evaluate CWE.StorageMediumExamples.sealedRegistry = sealedRegistry_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumExamples.sealedRegistry.context sealedRegistry_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumExamples.sealedRegistry.context CWE.StorageMediumExamples.sealedRegistry.commands) sealedRegistry_prepared.machine = .ok () sealedRegistry_machine_3 := by
    unfold EStateM.bind
    rw [sealedRegistry_initialize]
    exact sealedRegistry_run
  exact evaluate_prepared_execution _ _ _ sealedRegistry_prepare execution

end CWE.StorageMediumStages
