import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def unauthorizedRead_prepared : Prepared := ⟨{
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
theorem unauthorizedRead_prepare : prepare CWE.StorageMediumRuntimeExamples.unauthorizedRead = .ok unauthorizedRead_prepared := rfl
def unauthorizedRead_machine_0 : Machine := {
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
theorem unauthorizedRead_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.unauthorizedRead.context unauthorizedRead_prepared.allocations unauthorizedRead_prepared.machine = .ok () unauthorizedRead_machine_0 := rfl
def unauthorizedRead_command_0 : Command := CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])
def unauthorizedRead_machine_1 : Machine := {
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
  readings :=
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
        actor := Option.some 3, site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handles := [700],
        raw :=
          CWE.StorageMediumRuntime.Raw.file
            { path := [10], body := CWE.FileInformationRuntime.Body.data [700], values := [700] } }],
  recoveries := [], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.read,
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
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem unauthorizedRead_step_0 : framed (.command 0) (.command unauthorizedRead_command_0) (perform CWE.StorageMediumRuntimeExamples.unauthorizedRead.context unauthorizedRead_command_0) unauthorizedRead_machine_0 = .ok () unauthorizedRead_machine_1 := rfl
def unauthorizedRead_command_1 : Command := CWE.StorageMediumRuntime.Command.recover 0
def unauthorizedRead_machine_2 : Machine := {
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
  readings :=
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
        actor := Option.some 3, site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handles := [700],
        raw :=
          CWE.StorageMediumRuntime.Raw.file
            { path := [10], body := CWE.FileInformationRuntime.Body.data [700], values := [700] } }],
  recoveries := [{ reading := 0, values := [7] }], comparisons := [], images := [], rendered := [], checks := [],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.read,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.recovered,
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
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.recover 0),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.recover 0),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem unauthorizedRead_step_1 : framed (.command 1) (.command unauthorizedRead_command_1) (perform CWE.StorageMediumRuntimeExamples.unauthorizedRead.context unauthorizedRead_command_1) unauthorizedRead_machine_1 = .ok () unauthorizedRead_machine_2 := rfl
def unauthorizedRead_command_2 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.access (CWE.StorageMediumRuntime.Site.file [10])
def unauthorizedRead_machine_3 : Machine := {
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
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
  readings :=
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
        actor := Option.some 3, site := CWE.StorageMediumRuntime.Site.file [10],
        resource := { version := 0, key := CWE.StorageMediumRuntime.Key.file 1 }, handles := [700],
        raw :=
          CWE.StorageMediumRuntime.Raw.file
            { path := [10], body := CWE.FileInformationRuntime.Body.data [700], values := [700] } }],
  recoveries := [{ reading := 0, values := [7] }], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.access,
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
                registries := Option.some [], widgets := Option.some [],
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
      CWE.StorageMediumRuntime.Event.read,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.recovered,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.access,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 2)],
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
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.read 3 (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.recover 0),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation := CWE.StorageMediumRuntime.Operation.command (CWE.StorageMediumRuntime.Command.recover 0),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.access
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.access
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem unauthorizedRead_step_2 : framed (.command 2) (.command unauthorizedRead_command_2) (perform CWE.StorageMediumRuntimeExamples.unauthorizedRead.context unauthorizedRead_command_2) unauthorizedRead_machine_2 = .ok () unauthorizedRead_machine_3 := rfl
theorem unauthorizedRead_commands : CWE.StorageMediumRuntimeExamples.unauthorizedRead.commands = [unauthorizedRead_command_0,unauthorizedRead_command_1,unauthorizedRead_command_2] := rfl
theorem unauthorizedRead_run : run CWE.StorageMediumRuntimeExamples.unauthorizedRead.context CWE.StorageMediumRuntimeExamples.unauthorizedRead.commands unauthorizedRead_machine_0 = .ok () unauthorizedRead_machine_3 := by
  rw [unauthorizedRead_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.unauthorizedRead.context [(unauthorizedRead_command_0,0),(unauthorizedRead_command_1,1),(unauthorizedRead_command_2,2)] unauthorizedRead_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ unauthorizedRead_step_0
  apply runIndexed_success _ _ _ _ _ _ _ unauthorizedRead_step_1
  apply runIndexed_success _ _ _ _ _ _ _ unauthorizedRead_step_2
  exact runIndexed_nil _ _
def unauthorizedRead_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.unauthorizedRead unauthorizedRead_prepared.allocations (.ok () unauthorizedRead_machine_3)
theorem unauthorizedRead_evaluate : evaluate CWE.StorageMediumRuntimeExamples.unauthorizedRead = unauthorizedRead_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.unauthorizedRead.context unauthorizedRead_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.unauthorizedRead.context CWE.StorageMediumRuntimeExamples.unauthorizedRead.commands) unauthorizedRead_prepared.machine = .ok () unauthorizedRead_machine_3 := by
    unfold EStateM.bind
    rw [unauthorizedRead_initialize]
    exact unauthorizedRead_run
  exact evaluate_prepared_execution _ _ _ unauthorizedRead_prepare execution

end CWE.StorageMediumStages
