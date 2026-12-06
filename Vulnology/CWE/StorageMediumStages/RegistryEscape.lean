import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def registryEscape_prepared : Prepared := ⟨{
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
          { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
          { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
      filePaths := [(1, [10]), (3, [40, 41])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage := [], readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace := [], frames := [], failureAt := Option.none },[]⟩
theorem registryEscape_prepare : prepare CWE.StorageMediumRuntimeExamples.registryEscape = .ok registryEscape_prepared := rfl
def registryEscape_machine_0 : Machine := {
  world :=
    { version := 0,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
          { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
          { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
      filePaths := [(1, [10]), (3, [40, 41])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
        site := CWE.StorageMediumRuntime.Site.file [40, 41],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 3 }, handle := 0,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 0 }],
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
theorem registryEscape_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.registryEscape.context registryEscape_prepared.allocations registryEscape_prepared.machine = .ok () registryEscape_machine_0 := rfl
def registryEscape_command_0 : Command := CWE.StorageMediumRuntime.Command.bindRegistry 4 [40]
def registryEscape_machine_1 : Machine := {
  world :=
    { version := 1,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
          { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
          { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
      filePaths := [(1, [10]), (3, [40, 41])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
        site := CWE.StorageMediumRuntime.Site.file [40, 41],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 3 }, handle := 0,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 0 },
      {
        snapshot :=
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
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
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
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
        site := CWE.StorageMediumRuntime.Site.file [40, 41],
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.file 3 }, handle := 0,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 0 }],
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
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 [40]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 [40]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem registryEscape_step_0 : framed (.command 0) (.command registryEscape_command_0) (perform CWE.StorageMediumRuntimeExamples.registryEscape.context registryEscape_command_0) registryEscape_machine_0 = .ok () registryEscape_machine_1 := rfl
def registryEscape_command_1 : Command := CWE.StorageMediumRuntime.Command.registrySet 4 [42] [CWE.DataProtectionProtocol.Carrier.clear 8]
def registryEscape_machine_2 : Machine := {
  world :=
    { version := 1,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
          { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
          { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
      filePaths := [(1, [10]), (3, [40, 41])],
      heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
      registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
      passwords := Option.some [{ account := 44, site := CWE.StorageMediumRuntime.Site.file [10], current := 7 }] },
  storage :=
    [{
        snapshot :=
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
          { version := 0,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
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
        site := CWE.StorageMediumRuntime.Site.file [40, 41],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 3 }, handle := 0,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 0 },
      {
        snapshot :=
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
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
          { version := 1,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [700] },
                { id := 2, parent := Option.some 0, name := 40, body := CWE.FileInformationRuntime.Body.directory },
                { id := 3, parent := Option.some 2, name := 41, body := CWE.FileInformationRuntime.Body.data [0] }],
            filePaths := [(1, [10]), (3, [40, 41])],
            heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
            registries := Option.some [{ id := 4, root := [40], values := [] }], widgets := Option.some [],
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
        site := CWE.StorageMediumRuntime.Site.file [40, 41],
        resource := { version := 1, key := CWE.StorageMediumRuntime.Key.file 3 }, handle := 0,
        carrier := CWE.DataProtectionProtocol.Carrier.clear 0 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.registryBound,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1)],
  frames :=
    [{ position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.initialStorage,
        operation := CWE.StorageMediumRuntime.Operation.initialStorage,
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 [40]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.bindRegistry 4 [40]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [42] [CWE.DataProtectionProtocol.Carrier.clear 8]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.registrySet 4 [42] [CWE.DataProtectionProtocol.Carrier.clear 8]),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.failed CWE.StorageMediumRuntime.Failure.registryEscape }],
  failureAt := Option.some (CWE.StorageMediumRuntime.Position.command 1) }
theorem registryEscape_step_1 : framed (.command 1) (.command registryEscape_command_1) (perform CWE.StorageMediumRuntimeExamples.registryEscape.context registryEscape_command_1) registryEscape_machine_1 = .error (CWE.StorageMediumRuntime.Failure.registryEscape) registryEscape_machine_2 := rfl
theorem registryEscape_commands : CWE.StorageMediumRuntimeExamples.registryEscape.commands = [registryEscape_command_0,registryEscape_command_1] := rfl
theorem registryEscape_run : run CWE.StorageMediumRuntimeExamples.registryEscape.context CWE.StorageMediumRuntimeExamples.registryEscape.commands registryEscape_machine_0 = .error (CWE.StorageMediumRuntime.Failure.registryEscape) registryEscape_machine_2 := by
  rw [registryEscape_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.registryEscape.context [(registryEscape_command_0,0),(registryEscape_command_1,1)] registryEscape_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ registryEscape_step_0
  exact runIndexed_failure _ _ _ _ _ _ _ registryEscape_step_1
def registryEscape_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.registryEscape registryEscape_prepared.allocations (.error (CWE.StorageMediumRuntime.Failure.registryEscape) registryEscape_machine_2)
theorem registryEscape_evaluate : evaluate CWE.StorageMediumRuntimeExamples.registryEscape = registryEscape_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.registryEscape.context registryEscape_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.registryEscape.context CWE.StorageMediumRuntimeExamples.registryEscape.commands) registryEscape_prepared.machine = .error (CWE.StorageMediumRuntime.Failure.registryEscape) registryEscape_machine_2 := by
    unfold EStateM.bind
    rw [registryEscape_initialize]
    exact registryEscape_run
  exact evaluate_prepared_execution _ _ _ registryEscape_prepare execution

end CWE.StorageMediumStages
