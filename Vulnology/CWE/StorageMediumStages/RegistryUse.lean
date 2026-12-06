import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def registryUse_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
      filePaths := [(1, [10])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [], values := [[10]] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[]⟩
theorem registryUse_prepare : prepare CWE.StorageMediumRuntimeExamples.registryUse = .ok registryUse_prepared := rfl
def registryUse_machine_0 : Machine := {
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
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
theorem registryUse_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.registryUse.context registryUse_prepared.allocations registryUse_prepared.machine = .ok () registryUse_machine_0 := rfl
def registryUse_command_0 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry (CWE.StorageMediumRuntime.Site.file [10])
def registryUse_machine_1 : Machine := {
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.registry,
        storage :=
          {
            snapshot :=
              { version := 0,
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.data [700] }],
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
            resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
            carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.registry,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem registryUse_step_0 : framed (.command 0) (.command registryUse_command_0) (perform CWE.StorageMediumRuntimeExamples.registryUse.context registryUse_command_0) registryUse_machine_0 = .ok () registryUse_machine_1 := rfl
def registryUse_command_1 : Command := CWE.StorageMediumRuntime.Command.registryRemove 4 [20]
def registryUse_machine_2 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.registry,
        storage :=
          {
            snapshot :=
              { version := 0,
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.data [700] }],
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
            resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
            carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.registry,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.registryRemoved,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryRemove 4 [20]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryRemove 4 [20]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem registryUse_step_1 : framed (.command 1) (.command registryUse_command_1) (perform CWE.StorageMediumRuntimeExamples.registryUse.context registryUse_command_1) registryUse_machine_1 = .ok () registryUse_machine_2 := rfl
def registryUse_command_2 : Command := CWE.StorageMediumRuntime.Command.registryGet 4 [20]
def registryUse_machine_3 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] }],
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
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.registry,
        storage :=
          {
            snapshot :=
              { version := 0,
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.data [700] }],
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
            resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 700,
            carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.registry,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.registryRemoved,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.registry
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryRemove 4 [20]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryRemove 4 [20]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryGet 4 [20]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.registryGet 4 [20]),
        outcome :=
          CWE.StorageMediumRuntime.AttemptOutcome.failed
            (CWE.StorageMediumRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPath) }],
  failureAt := Option.some (CWE.StorageMediumRuntime.Position.command 2) }
theorem registryUse_step_2 : framed (.command 2) (.command registryUse_command_2) (perform CWE.StorageMediumRuntimeExamples.registryUse.context registryUse_command_2) registryUse_machine_2 = .error (CWE.StorageMediumRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPath) registryUse_machine_3 := rfl
theorem registryUse_commands : CWE.StorageMediumRuntimeExamples.registryUse.commands = [registryUse_command_0,registryUse_command_1,registryUse_command_2] := rfl
theorem registryUse_run : run CWE.StorageMediumRuntimeExamples.registryUse.context CWE.StorageMediumRuntimeExamples.registryUse.commands registryUse_machine_0 = .error (CWE.StorageMediumRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPath) registryUse_machine_3 := by
  rw [registryUse_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.registryUse.context [(registryUse_command_0,0),(registryUse_command_1,1),(registryUse_command_2,2)] registryUse_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ registryUse_step_0
  apply runIndexed_success _ _ _ _ _ _ _ registryUse_step_1
  exact runIndexed_failure _ _ _ _ _ _ _ registryUse_step_2
def registryUse_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.registryUse registryUse_prepared.allocations (.error (CWE.StorageMediumRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPath) registryUse_machine_3)
theorem registryUse_evaluate : evaluate CWE.StorageMediumRuntimeExamples.registryUse = registryUse_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.registryUse.context registryUse_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.registryUse.context CWE.StorageMediumRuntimeExamples.registryUse.commands) registryUse_prepared.machine = .error (CWE.StorageMediumRuntime.Failure.file CWE.FileInformationRuntime.Failure.unknownPath) registryUse_machine_3 := by
    unfold EStateM.bind
    rw [registryUse_initialize]
    exact registryUse_run
  exact evaluate_prepared_execution _ _ _ registryUse_prepare execution

end CWE.StorageMediumStages
