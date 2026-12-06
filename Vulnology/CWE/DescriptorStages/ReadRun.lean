import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def readRun_prepared : Prepared :=
  { process := { values := [], sensitivity := [], visibility := Option.none, knownKeys := Option.none },
    context :=
      {
        files :=
          { routes := [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct)],
            capabilities :=
              [((0, [10], CWE.FileInformationRuntime.Access.open), Bool.true),
                ((0, [10], CWE.FileInformationRuntime.Access.read), Bool.true),
                ((1, [10], CWE.FileInformationRuntime.Access.open), Bool.false),
                ((1, [10], CWE.FileInformationRuntime.Access.read), Bool.false)],
            writable := [([10], Bool.true)], sensitivity := [], informationAuthorization := [],
            containerAuthorization := [], intendedSourceAccess := [],
            handlers := [([10], CWE.FileInformationRuntime.Handler.raw)], documentRoot := Option.some Option.none },
        writeAuthority := Option.some [((0, [10]), Bool.true), ((1, [10]), Bool.false)],
        resources := Option.some [({ path := [10], node := 1 }, { productOnly := Bool.true, sensitive := Bool.true })],
        phases :=
          Option.some
            [((1, CWE.DescriptorRuntime.Phase.forked), { productMember := Bool.true, untrusted := Bool.false }),
              ((1, CWE.DescriptorRuntime.Phase.executed), { productMember := Bool.false, untrusted := Bool.true })],
        authority :=
          Option.some
            [((1, CWE.DescriptorRuntime.Phase.forked, { path := [10], node := 1 },
                  CWE.DescriptorRuntime.IoOperation.read),
                Bool.true),
              ((1, CWE.DescriptorRuntime.Phase.executed, { path := [10], node := 1 },
                  CWE.DescriptorRuntime.IoOperation.read),
                Bool.false),
              ((1, CWE.DescriptorRuntime.Phase.forked, { path := [10], node := 1 },
                  CWE.DescriptorRuntime.IoOperation.write),
                Bool.true),
              ((1, CWE.DescriptorRuntime.Phase.executed, { path := [10], node := 1 },
                  CWE.DescriptorRuntime.IoOperation.write),
                Bool.false)] },
    machine :=
      {
        files :=
          {
            store :=
              [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
            handles := [], trace := [] },
        processes :=
          {
            processes :=
              [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
            environment := [], invocations := [], storage := [], readings := [], recoveries := [], trace := [] },
        version := 0, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.initial)],
        slots := [], usedSlots := [], openings := [], invocations := [], exposures := [], readings := [], writings := [],
        frames := [],
        pending :=
          [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
            CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
            CWE.DescriptorRuntime.Input.read 1 7, CWE.DescriptorRuntime.Input.read 0 7],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
        CWE.DescriptorRuntime.Input.read 1 7, CWE.DescriptorRuntime.Input.read 0 7] }
theorem readRun_prepare : prepare CWE.DescriptorExamples.readRequest = .ok readRun_prepared := rfl
def readRun_machine_0 : Machine := readRun_prepared.machine
def readRun_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def readRun_command_1 : Input :=
  CWE.DescriptorRuntime.Input.forkChild 0 1
def readRun_command_2 : Input :=
  CWE.DescriptorRuntime.Input.execChild 1
def readRun_command_3 : Input :=
  CWE.DescriptorRuntime.Input.read 1 7
def readRun_command_4 : Input :=
  CWE.DescriptorRuntime.Input.read 0 7
def readRun_raw_0 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }],
        trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [], invocations := [], storage := [], readings := [], recoveries := [], trace := [] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.initial)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7)],
    openings :=
      [{ command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
          handle := { number := 0, path := [10], node := 1 },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations := [], exposures := [], readings := [], writings := [], frames := [],
    pending :=
      [CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
        CWE.DescriptorRuntime.Input.read 1 7, CWE.DescriptorRuntime.Input.read 0 7],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem readRun_step_0 : dispatch readRun_prepared.process readRun_prepared.context 0 readRun_command_0 {readRun_machine_0 with pending := [readRun_command_1,readRun_command_2,readRun_command_3,readRun_command_4], trace := readRun_machine_0.trace ++ [.started 0 readRun_command_0.kind]} = .ok () readRun_raw_0 := rfl
def readRun_machine_1 : Machine := framedSuccess readRun_machine_0 readRun_command_0 0 readRun_raw_0
def readRun_raw_1 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }],
        trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [],
        invocations :=
          [{ occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none }],
        storage := [], readings := [], recoveries := [], trace := [CWE.ProcessInformationRuntime.Event.invoked] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.forked)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7)],
    openings :=
      [{ command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
          handle := { number := 0, path := [10], node := 1 },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations :=
      [{ command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures :=
      [{
          invocation :=
            { command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.true, untrusted := Bool.false },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.true)] }],
    readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none }],
    pending :=
      [CWE.DescriptorRuntime.Input.execChild 1, CWE.DescriptorRuntime.Input.read 1 7,
        CWE.DescriptorRuntime.Input.read 0 7],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked] }
theorem readRun_step_1 : dispatch readRun_prepared.process readRun_prepared.context 1 readRun_command_1 {readRun_machine_1 with pending := [readRun_command_2,readRun_command_3,readRun_command_4], trace := readRun_machine_1.trace ++ [.started 1 readRun_command_1.kind]} = .ok () readRun_raw_1 := rfl
def readRun_machine_2 : Machine := framedSuccess readRun_machine_1 readRun_command_1 1 readRun_raw_1
def readRun_raw_2 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }],
        trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [],
        invocations :=
          [{ occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none },
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none }],
        storage := [], readings := [], recoveries := [],
        trace := [CWE.ProcessInformationRuntime.Event.invoked, CWE.ProcessInformationRuntime.Event.invoked] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7)],
    openings :=
      [{ command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
          handle := { number := 0, path := [10], node := 1 },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations :=
      [{ command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } },
        { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures :=
      [{
          invocation :=
            { command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.true, untrusted := Bool.false },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.true)] },
        {
          invocation :=
            { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.false, untrusted := Bool.true },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.false)] }],
    readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.read 1 7, CWE.DescriptorRuntime.Input.read 0 7], failureAt := Option.none,
    failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.executed] }
theorem readRun_step_2 : dispatch readRun_prepared.process readRun_prepared.context 2 readRun_command_2 {readRun_machine_2 with pending := [readRun_command_3,readRun_command_4], trace := readRun_machine_2.trace ++ [.started 2 readRun_command_2.kind]} = .ok () readRun_raw_2 := rfl
def readRun_machine_3 : Machine := framedSuccess readRun_machine_2 readRun_command_2 2 readRun_raw_2
def readRun_raw_3 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }],
        trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [],
        invocations :=
          [{ occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none },
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none }],
        storage := [], readings := [], recoveries := [],
        trace := [CWE.ProcessInformationRuntime.Event.invoked, CWE.ProcessInformationRuntime.Event.invoked] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7)],
    openings :=
      [{ command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
          handle := { number := 0, path := [10], node := 1 },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations :=
      [{ command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } },
        { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures :=
      [{
          invocation :=
            { command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.true, untrusted := Bool.false },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.true)] },
        {
          invocation :=
            { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.false, untrusted := Bool.true },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.false)] }],
    readings :=
      [{ owner := { reference := 1, operatingSystem := 1, pid := 11 },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          artifact := { path := [10], body := CWE.FileInformationRuntime.Body.data [42], values := [42] } }],
    writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.execChild 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.read 0 7], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec, CWE.DescriptorRuntime.Event.executed,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read] }
theorem readRun_step_3 : dispatch readRun_prepared.process readRun_prepared.context 3 readRun_command_3 {readRun_machine_3 with pending := [readRun_command_4], trace := readRun_machine_3.trace ++ [.started 3 readRun_command_3.kind]} = .ok () readRun_raw_3 := rfl
def readRun_machine_4 : Machine := framedSuccess readRun_machine_3 readRun_command_3 3 readRun_raw_3
def readRun_raw_4 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }],
        trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [],
        invocations :=
          [{ occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none },
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none }],
        storage := [], readings := [], recoveries := [],
        trace := [CWE.ProcessInformationRuntime.Event.invoked, CWE.ProcessInformationRuntime.Event.invoked] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7)],
    openings :=
      [{ command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
          handle := { number := 0, path := [10], node := 1 },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations :=
      [{ command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } },
        { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures :=
      [{
          invocation :=
            { command := 1, phase := CWE.DescriptorRuntime.Phase.forked,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.true, untrusted := Bool.false },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.true)] },
        {
          invocation :=
            { command := 2, phase := CWE.DescriptorRuntime.Phase.executed,
              parent := { reference := 0, operatingSystem := 1, pid := 10 },
              child := { reference := 1, operatingSystem := 1, pid := 11 },
              actual :=
                { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
                  visibility := [], knownKeys := Option.none } },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          resourceFacts := { productOnly := Bool.true, sensitive := Bool.true },
          phaseFacts := { productMember := Bool.false, untrusted := Bool.true },
          authority := [(CWE.DescriptorRuntime.IoOperation.read, Bool.false)] }],
    readings :=
      [{ owner := { reference := 1, operatingSystem := 1, pid := 11 },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          artifact := { path := [10], body := CWE.FileInformationRuntime.Body.data [42], values := [42] } },
        { owner := { reference := 0, operatingSystem := 1, pid := 10 },
          slot :=
            { owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 0, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7,
              handle := { number := 0, path := [10], node := 1 },
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [42] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          artifact := { path := [10], body := CWE.FileInformationRuntime.Body.data [42], values := [42] } }],
    writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.execChild 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 3, input := CWE.DescriptorRuntime.Input.read 1 7, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec, CWE.DescriptorRuntime.Event.executed,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read,
        CWE.DescriptorRuntime.Event.completed 3 CWE.DescriptorRuntime.InputKind.read,
        CWE.DescriptorRuntime.Event.started 4 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read] }
theorem readRun_step_4 : dispatch readRun_prepared.process readRun_prepared.context 4 readRun_command_4 {readRun_machine_4 with pending := [], trace := readRun_machine_4.trace ++ [.started 4 readRun_command_4.kind]} = .ok () readRun_raw_4 := rfl
def readRun_machine_5 : Machine := framedSuccess readRun_machine_4 readRun_command_4 4 readRun_raw_4
theorem readRun_commands : readRun_prepared.commands.zipIdx = [(readRun_command_0,0),(readRun_command_1,1),(readRun_command_2,2),(readRun_command_3,3),(readRun_command_4,4)] := rfl
theorem readRun_run : runIndexed readRun_prepared.process readRun_prepared.context readRun_prepared.commands.zipIdx readRun_machine_0 = readRun_machine_5 := by
  rw [readRun_commands]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl readRun_step_0]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl readRun_step_1]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl readRun_step_2]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl readRun_step_3]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl readRun_step_4]
  rfl
def readRun_value : Evaluation := ⟨CWE.DescriptorExamples.readRequest,.ok readRun_machine_5,readRun_machine_5.failure⟩
theorem readRun_evaluate : evaluate CWE.DescriptorExamples.readRequest = readRun_value := by
  simp only [evaluate,readRun_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.readRequest (.ok machine) machine.failure) readRun_run

end CWE.DescriptorStages
