import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def releaseWindow_prepared : Prepared :=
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
            CWE.DescriptorRuntime.Input.read 0 7,
            CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
            CWE.DescriptorRuntime.Input.close 0 7],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.read 0 7,
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.close 0 7] }
theorem releaseWindow_prepare : prepare CWE.DescriptorExamples.releaseWindowRequest = .ok releaseWindow_prepared := rfl
def releaseWindow_machine_0 : Machine := releaseWindow_prepared.machine
def releaseWindow_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def releaseWindow_command_1 : Input :=
  CWE.DescriptorRuntime.Input.read 0 7
def releaseWindow_command_2 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def releaseWindow_command_3 : Input :=
  CWE.DescriptorRuntime.Input.close 0 7
def releaseWindow_raw_0 : Machine :=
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
      [CWE.DescriptorRuntime.Input.read 0 7,
        CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.close 0 7],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem releaseWindow_step_0 : dispatch releaseWindow_prepared.process releaseWindow_prepared.context 0 releaseWindow_command_0 {releaseWindow_machine_0 with pending := [releaseWindow_command_1,releaseWindow_command_2,releaseWindow_command_3], trace := releaseWindow_machine_0.trace ++ [.started 0 releaseWindow_command_0.kind]} = .ok () releaseWindow_raw_0 := rfl
def releaseWindow_machine_1 : Machine := framedSuccess releaseWindow_machine_0 releaseWindow_command_0 0 releaseWindow_raw_0
def releaseWindow_raw_1 : Machine :=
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
    invocations := [], exposures := [],
    readings :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 },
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
          beforeVersion := 0, afterVersion := 1, error := Option.none }],
    pending :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.close 0 7],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read] }
theorem releaseWindow_step_1 : dispatch releaseWindow_prepared.process releaseWindow_prepared.context 1 releaseWindow_command_1 {releaseWindow_machine_1 with pending := [releaseWindow_command_2,releaseWindow_command_3], trace := releaseWindow_machine_1.trace ++ [.started 1 releaseWindow_command_1.kind]} = .ok () releaseWindow_raw_1 := rfl
def releaseWindow_machine_2 : Machine := framedSuccess releaseWindow_machine_1 releaseWindow_command_1 1 releaseWindow_raw_1
def releaseWindow_raw_2 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 0, path := [10], node := 1 }, { number := 1, path := [10], node := 1 }],
        trace :=
          [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 },
            CWE.FileInformationRuntime.Event.opened { number := 1, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [], invocations := [], storage := [], readings := [], recoveries := [], trace := [] },
    version := 2, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.initial)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 7, opening := 0,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8, opening := 1,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (0, 8)],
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
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { command := 2, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8,
          handle := { number := 1, path := [10], node := 1 },
          resource :=
            { version := 2,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations := [], exposures := [],
    readings :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 },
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
        { index := 1, input := CWE.DescriptorRuntime.Input.read 0 7, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.close 0 7], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.read,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem releaseWindow_step_2 : dispatch releaseWindow_prepared.process releaseWindow_prepared.context 2 releaseWindow_command_2 {releaseWindow_machine_2 with pending := [releaseWindow_command_3], trace := releaseWindow_machine_2.trace ++ [.started 2 releaseWindow_command_2.kind]} = .ok () releaseWindow_raw_2 := rfl
def releaseWindow_machine_3 : Machine := framedSuccess releaseWindow_machine_2 releaseWindow_command_2 2 releaseWindow_raw_2
def releaseWindow_raw_3 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [{ number := 1, path := [10], node := 1 }],
        trace :=
          [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 },
            CWE.FileInformationRuntime.Event.opened { number := 1, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [], invocations := [], storage := [], readings := [], recoveries := [], trace := [] },
    version := 2, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.initial)],
    slots :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8, opening := 1,
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    usedSlots := [(0, 7), (0, 8)],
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
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } },
        { command := 2, owner := { reference := 0, operatingSystem := 1, pid := 10 }, descriptor := 8,
          handle := { number := 1, path := [10], node := 1 },
          resource :=
            { version := 2,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] } },
          mode := CWE.DescriptorRuntime.Mode.read, flags := { closeOnFork := Bool.false, closeOnExec := Bool.false } }],
    invocations := [], exposures := [],
    readings :=
      [{ owner := { reference := 0, operatingSystem := 1, pid := 10 },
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
        { index := 1, input := CWE.DescriptorRuntime.Input.read 0 7, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 8 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 1, afterVersion := 2, error := Option.none }],
    pending := [], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.read, CWE.DescriptorRuntime.Event.read,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.read,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.close, CWE.DescriptorRuntime.Event.closed] }
theorem releaseWindow_step_3 : dispatch releaseWindow_prepared.process releaseWindow_prepared.context 3 releaseWindow_command_3 {releaseWindow_machine_3 with pending := [], trace := releaseWindow_machine_3.trace ++ [.started 3 releaseWindow_command_3.kind]} = .ok () releaseWindow_raw_3 := rfl
def releaseWindow_machine_4 : Machine := framedSuccess releaseWindow_machine_3 releaseWindow_command_3 3 releaseWindow_raw_3
theorem releaseWindow_commands : releaseWindow_prepared.commands.zipIdx = [(releaseWindow_command_0,0),(releaseWindow_command_1,1),(releaseWindow_command_2,2),(releaseWindow_command_3,3)] := rfl
theorem releaseWindow_run : runIndexed releaseWindow_prepared.process releaseWindow_prepared.context releaseWindow_prepared.commands.zipIdx releaseWindow_machine_0 = releaseWindow_machine_4 := by
  rw [releaseWindow_commands]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl releaseWindow_step_0]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl releaseWindow_step_1]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl releaseWindow_step_2]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl releaseWindow_step_3]
  rfl
def releaseWindow_value : Evaluation := ⟨CWE.DescriptorExamples.releaseWindowRequest,.ok releaseWindow_machine_4,releaseWindow_machine_4.failure⟩
theorem releaseWindow_evaluate : evaluate CWE.DescriptorExamples.releaseWindowRequest = releaseWindow_value := by
  simp only [evaluate,releaseWindow_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.releaseWindowRequest (.ok machine) machine.failure) releaseWindow_run

end CWE.DescriptorStages
