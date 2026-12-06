import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def writeRun_prepared : Prepared :=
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
          [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
            CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
            CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
            CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
            CWE.DescriptorRuntime.Input.read 0 8],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
        CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 8] }
theorem writeRun_prepare : prepare CWE.DescriptorExamples.writeRequest = .ok writeRun_prepared := rfl
def writeRun_machine_0 : Machine := writeRun_prepared.machine
def writeRun_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def writeRun_command_1 : Input :=
  CWE.DescriptorRuntime.Input.forkChild 0 1
def writeRun_command_2 : Input :=
  CWE.DescriptorRuntime.Input.execChild 1
def writeRun_command_3 : Input :=
  CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99])
def writeRun_command_4 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def writeRun_command_5 : Input :=
  CWE.DescriptorRuntime.Input.read 0 8
def writeRun_raw_0 : Machine :=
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations := [], exposures := [], readings := [], writings := [], frames := [],
    pending :=
      [CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1,
        CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 8],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem writeRun_step_0 : dispatch writeRun_prepared.process writeRun_prepared.context 0 writeRun_command_0 {writeRun_machine_0 with pending := [writeRun_command_1,writeRun_command_2,writeRun_command_3,writeRun_command_4,writeRun_command_5], trace := writeRun_machine_0.trace ++ [.started 0 writeRun_command_0.kind]} = .ok () writeRun_raw_0 := rfl
def writeRun_machine_1 : Machine := framedSuccess writeRun_machine_0 writeRun_command_0 0 writeRun_raw_0
def writeRun_raw_1 : Machine :=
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.true)] }],
    readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none }],
    pending :=
      [CWE.DescriptorRuntime.Input.execChild 1,
        CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 8],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked] }
theorem writeRun_step_1 : dispatch writeRun_prepared.process writeRun_prepared.context 1 writeRun_command_1 {writeRun_machine_1 with pending := [writeRun_command_2,writeRun_command_3,writeRun_command_4,writeRun_command_5], trace := writeRun_machine_1.trace ++ [.started 1 writeRun_command_1.kind]} = .ok () writeRun_raw_1 := rfl
def writeRun_machine_2 : Machine := framedSuccess writeRun_machine_1 writeRun_command_1 1 writeRun_raw_1
def writeRun_raw_2 : Machine :=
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.true)] },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.false)] }],
    readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending :=
      [CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 8],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.executed] }
theorem writeRun_step_2 : dispatch writeRun_prepared.process writeRun_prepared.context 2 writeRun_command_2 {writeRun_machine_2 with pending := [writeRun_command_3,writeRun_command_4,writeRun_command_5], trace := writeRun_machine_2.trace ++ [.started 2 writeRun_command_2.kind]} = .ok () writeRun_raw_2 := rfl
def writeRun_machine_3 : Machine := framedSuccess writeRun_machine_2 writeRun_command_2 2 writeRun_raw_2
def writeRun_raw_3 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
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
    version := 2, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.true)] },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.false)] }],
    readings := [],
    writings :=
      [{ owner := { reference := 1, operatingSystem := 1, pid := 11 },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          before :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          after :=
            { version := 2,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
          body := CWE.FileInformationRuntime.Body.data [99] }],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.execChild 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 8],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec, CWE.DescriptorRuntime.Event.executed,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.write,
        CWE.DescriptorRuntime.Event.written] }
theorem writeRun_step_3 : dispatch writeRun_prepared.process writeRun_prepared.context 3 writeRun_command_3 {writeRun_machine_3 with pending := [writeRun_command_4,writeRun_command_5], trace := writeRun_machine_3.trace ++ [.started 3 writeRun_command_3.kind]} = .ok () writeRun_raw_3 := rfl
def writeRun_machine_4 : Machine := framedSuccess writeRun_machine_3 writeRun_command_3 3 writeRun_raw_3
def writeRun_raw_4 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
        handles := [{ number := 0, path := [10], node := 1 }, { number := 1, path := [10], node := 1 }],
        trace :=
          [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 },
            CWE.FileInformationRuntime.Event.opened { number := 1, path := [10], node := 1 }] },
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
    version := 3, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8, opening := 1,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7), (0, 8)],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { command := 4, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8,
          handle := { number := 1, path := [10], node := 1 },
          resource :=
            { version := 3,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.true)] },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.false)] }],
    readings := [],
    writings :=
      [{ owner := { reference := 1, operatingSystem := 1, pid := 11 },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          before :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          after :=
            { version := 2,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
          body := CWE.FileInformationRuntime.Body.data [99] }],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.execChild 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 3, input := CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
          beforeVersion := 1, afterVersion := 2, error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.read 0 8], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec, CWE.DescriptorRuntime.Event.executed,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.write, CWE.DescriptorRuntime.Event.written,
        CWE.DescriptorRuntime.Event.completed 3 CWE.DescriptorRuntime.InputKind.write,
        CWE.DescriptorRuntime.Event.started 4 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem writeRun_step_4 : dispatch writeRun_prepared.process writeRun_prepared.context 4 writeRun_command_4 {writeRun_machine_4 with pending := [writeRun_command_5], trace := writeRun_machine_4.trace ++ [.started 4 writeRun_command_4.kind]} = .ok () writeRun_raw_4 := rfl
def writeRun_machine_5 : Machine := framedSuccess writeRun_machine_4 writeRun_command_4 4 writeRun_raw_4
def writeRun_raw_5 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
        handles := [{ number := 0, path := [10], node := 1 }, { number := 1, path := [10], node := 1 }],
        trace :=
          [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 },
            CWE.FileInformationRuntime.Event.opened { number := 1, path := [10], node := 1 }] },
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
    version := 3, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.executed)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8, opening := 1,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (1, 7), (0, 8)],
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
          mode := CWE.DescriptorRuntime.Mode.write, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { command := 4, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8,
          handle := { number := 1, path := [10], node := 1 },
          resource :=
            { version := 3,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.true)] },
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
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
          authority := [(CWE.DescriptorRuntime.IoOperation.write, Bool.false)] }],
    readings :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 },
          slot :=
            { owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8, opening := 1,
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          opening :=
            { command := 4, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8,
              handle := { number := 1, path := [10], node := 1 },
              resource :=
                { version := 3,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
              mode := CWE.DescriptorRuntime.Mode.read,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          resource :=
            { version := 3,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
          artifact := { path := [10], body := CWE.FileInformationRuntime.Body.data [99], values := [99] } }],
    writings :=
      [{ owner := { reference := 1, operatingSystem := 1, pid := 11 },
          slot :=
            { owner := { reference := 1, operatingSystem := 1, pid := 11 }, descriptor := 7, opening := 0,
              mode := CWE.DescriptorRuntime.Mode.write,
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
              mode := CWE.DescriptorRuntime.Mode.write,
              flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
          before :=
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          after :=
            { version := 2,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [99] } },
          body := CWE.FileInformationRuntime.Body.data [99] }],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.execChild 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 3, input := CWE.DescriptorRuntime.Input.write 1 7 (CWE.FileInformationRuntime.Body.data [99]),
          beforeVersion := 1, afterVersion := 2, error := Option.none },
        { index := 4,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 2, afterVersion := 3, error := Option.none }],
    pending := [], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.exec, CWE.DescriptorRuntime.Event.executed,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.write, CWE.DescriptorRuntime.Event.written,
        CWE.DescriptorRuntime.Event.completed 3 CWE.DescriptorRuntime.InputKind.write,
        CWE.DescriptorRuntime.Event.started 4 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 4 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 5 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read] }
theorem writeRun_step_5 : dispatch writeRun_prepared.process writeRun_prepared.context 5 writeRun_command_5 {writeRun_machine_5 with pending := [], trace := writeRun_machine_5.trace ++ [.started 5 writeRun_command_5.kind]} = .ok () writeRun_raw_5 := rfl
def writeRun_machine_6 : Machine := framedSuccess writeRun_machine_5 writeRun_command_5 5 writeRun_raw_5
theorem writeRun_commands : writeRun_prepared.commands.zipIdx = [(writeRun_command_0,0),(writeRun_command_1,1),(writeRun_command_2,2),(writeRun_command_3,3),(writeRun_command_4,4),(writeRun_command_5,5)] := rfl
theorem writeRun_run : runIndexed writeRun_prepared.process writeRun_prepared.context writeRun_prepared.commands.zipIdx writeRun_machine_0 = writeRun_machine_6 := by
  rw [writeRun_commands]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_0]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_1]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_2]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_3]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_4]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl writeRun_step_5]
  rfl
def writeRun_value : Evaluation := ⟨CWE.DescriptorExamples.writeRequest,.ok writeRun_machine_6,writeRun_machine_6.failure⟩
theorem writeRun_evaluate : evaluate CWE.DescriptorExamples.writeRequest = writeRun_value := by
  simp only [evaluate,writeRun_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.writeRequest (.ok machine) machine.failure) writeRun_run

end CWE.DescriptorStages
