import Vulnology.Mod.StorageMediumScenarios

/-! Generated candidate states with ordinary kernel equations. Regenerate via
 storage-medium-stage-generator.py; compiled candidate evaluation adds no axiom. -/
namespace CWE.StorageMediumStages
open CWE.StorageMediumRuntime
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def recreatedFile_prepared : Prepared := ⟨{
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
theorem recreatedFile_prepare : prepare CWE.StorageMediumRuntimeExamples.recreatedFile = .ok recreatedFile_prepared := rfl
def recreatedFile_machine_0 : Machine := {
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
theorem recreatedFile_initialize : initializeStorage CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_prepared.allocations recreatedFile_prepared.machine = .ok () recreatedFile_machine_0 := rfl
def recreatedFile_command_0 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file (CWE.StorageMediumRuntime.Site.file [10])
def recreatedFile_machine_1 : Machine := {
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.file,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.file,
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem recreatedFile_step_0 : framed (.command 0) (.command recreatedFile_command_0) (perform CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_command_0) recreatedFile_machine_0 = .ok () recreatedFile_machine_1 := rfl
def recreatedFile_command_1 : Command := CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])
def recreatedFile_machine_2 : Machine := {
  world :=
    { version := 1,
      store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory }],
      filePaths := [], heap := { nextLifetime := 1, nextOccurrence := 0, resources := [], events := [], audit := [] },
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
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.file,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.file,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.removed,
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem recreatedFile_step_1 : framed (.command 1) (.command recreatedFile_command_1) (perform CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_command_1) recreatedFile_machine_1 = .ok () recreatedFile_machine_2 := rfl
def recreatedFile_command_2 : Command := CWE.StorageMediumRuntime.Command.create [] 10 1 (CWE.FileInformationRuntime.Body.data [900])
def recreatedFile_machine_3 : Machine := {
  world :=
    { version := 2,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 2,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.file,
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
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.file,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.removed,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2),
      CWE.StorageMediumRuntime.Event.created,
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.create [] 10 1 (CWE.FileInformationRuntime.Body.data [900])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.create [] 10 1 (CWE.FileInformationRuntime.Body.data [900])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem recreatedFile_step_2 : framed (.command 2) (.command recreatedFile_command_2) (perform CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_command_2) recreatedFile_machine_2 = .ok () recreatedFile_machine_3 := rfl
def recreatedFile_command_3 : Command := CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file (CWE.StorageMediumRuntime.Site.file [10])
def recreatedFile_machine_4 : Machine := {
  world :=
    { version := 2,
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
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
        carrier := CWE.DataProtectionProtocol.Carrier.clear 7 },
      {
        snapshot :=
          { version := 2,
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [900] }],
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
        resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
        carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 }],
  readings := [], recoveries := [], comparisons := [], images := [], rendered := [],
  checks :=
    [{ focus := CWE.StorageMediumRuntime.Focus.file,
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
        native := Option.none, image := Option.none },
      { focus := CWE.StorageMediumRuntime.Focus.file,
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
            resource := { version := 2, key := CWE.StorageMediumRuntime.Key.file 1 }, handle := 900,
            carrier := CWE.DataProtectionProtocol.Carrier.idealSealed 50 7 },
        native := Option.none, image := Option.none }],
  trace :=
    [CWE.StorageMediumRuntime.Event.started CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.initialStorage,
      CWE.StorageMediumRuntime.Event.completed CWE.StorageMediumRuntime.Position.initialStorage,
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.file,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 0),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.removed,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 1),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 2),
      CWE.StorageMediumRuntime.Event.created,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 2),
      CWE.StorageMediumRuntime.Event.started (CWE.StorageMediumRuntime.Position.command 3),
      CWE.StorageMediumRuntime.Event.checked CWE.StorageMediumRuntime.Focus.file,
      CWE.StorageMediumRuntime.Event.completed (CWE.StorageMediumRuntime.Position.command 3)],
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
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 0,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 1,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.remove (CWE.StorageMediumRuntime.Site.file [20])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.create [] 10 1 (CWE.FileInformationRuntime.Body.data [900])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 2,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.create [] 10 1 (CWE.FileInformationRuntime.Body.data [900])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed },
      { position := CWE.StorageMediumRuntime.Position.command 3,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.started },
      { position := CWE.StorageMediumRuntime.Position.command 3,
        operation :=
          CWE.StorageMediumRuntime.Operation.command
            (CWE.StorageMediumRuntime.Command.check CWE.StorageMediumRuntime.Focus.file
              (CWE.StorageMediumRuntime.Site.file [10])),
        outcome := CWE.StorageMediumRuntime.AttemptOutcome.completed }],
  failureAt := Option.none }
theorem recreatedFile_step_3 : framed (.command 3) (.command recreatedFile_command_3) (perform CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_command_3) recreatedFile_machine_3 = .ok () recreatedFile_machine_4 := rfl
theorem recreatedFile_commands : CWE.StorageMediumRuntimeExamples.recreatedFile.commands = [recreatedFile_command_0,recreatedFile_command_1,recreatedFile_command_2,recreatedFile_command_3] := rfl
theorem recreatedFile_run : run CWE.StorageMediumRuntimeExamples.recreatedFile.context CWE.StorageMediumRuntimeExamples.recreatedFile.commands recreatedFile_machine_0 = .ok () recreatedFile_machine_4 := by
  rw [recreatedFile_commands]
  change runIndexed CWE.StorageMediumRuntimeExamples.recreatedFile.context [(recreatedFile_command_0,0),(recreatedFile_command_1,1),(recreatedFile_command_2,2),(recreatedFile_command_3,3)] recreatedFile_machine_0 = _
  apply runIndexed_success _ _ _ _ _ _ _ recreatedFile_step_0
  apply runIndexed_success _ _ _ _ _ _ _ recreatedFile_step_1
  apply runIndexed_success _ _ _ _ _ _ _ recreatedFile_step_2
  apply runIndexed_success _ _ _ _ _ _ _ recreatedFile_step_3
  exact runIndexed_nil _ _
def recreatedFile_value : Evaluation := finishEvaluation CWE.StorageMediumRuntimeExamples.recreatedFile recreatedFile_prepared.allocations (.ok () recreatedFile_machine_4)
theorem recreatedFile_evaluate : evaluate CWE.StorageMediumRuntimeExamples.recreatedFile = recreatedFile_value := by
  have execution : EStateM.bind (initializeStorage CWE.StorageMediumRuntimeExamples.recreatedFile.context recreatedFile_prepared.allocations) (fun _ : Unit => run CWE.StorageMediumRuntimeExamples.recreatedFile.context CWE.StorageMediumRuntimeExamples.recreatedFile.commands) recreatedFile_prepared.machine = .ok () recreatedFile_machine_4 := by
    unfold EStateM.bind
    rw [recreatedFile_initialize]
    exact recreatedFile_run
  exact evaluate_prepared_execution _ _ _ recreatedFile_prepare execution

end CWE.StorageMediumStages
