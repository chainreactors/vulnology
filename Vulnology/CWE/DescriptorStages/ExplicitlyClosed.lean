import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def explicitlyClosed_prepared : Prepared :=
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
            CWE.DescriptorRuntime.Input.close 0 7, CWE.DescriptorRuntime.Input.forkChild 0 1,
            CWE.DescriptorRuntime.Input.execChild 1],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.close 0 7, CWE.DescriptorRuntime.Input.forkChild 0 1,
        CWE.DescriptorRuntime.Input.execChild 1] }
theorem explicitlyClosed_prepare : prepare CWE.DescriptorExamples.explicitlyClosedRequest = .ok explicitlyClosed_prepared := rfl
def explicitlyClosed_machine_0 : Machine := explicitlyClosed_prepared.machine
def explicitlyClosed_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def explicitlyClosed_command_1 : Input :=
  CWE.DescriptorRuntime.Input.close 0 7
def explicitlyClosed_command_2 : Input :=
  CWE.DescriptorRuntime.Input.forkChild 0 1
def explicitlyClosed_command_3 : Input :=
  CWE.DescriptorRuntime.Input.execChild 1
def explicitlyClosed_raw_0 : Machine :=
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
      [CWE.DescriptorRuntime.Input.close 0 7, CWE.DescriptorRuntime.Input.forkChild 0 1,
        CWE.DescriptorRuntime.Input.execChild 1],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem explicitlyClosed_step_0 : dispatch explicitlyClosed_prepared.process explicitlyClosed_prepared.context 0 explicitlyClosed_command_0 {explicitlyClosed_machine_0 with pending := [explicitlyClosed_command_1,explicitlyClosed_command_2,explicitlyClosed_command_3], trace := explicitlyClosed_machine_0.trace ++ [.started 0 explicitlyClosed_command_0.kind]} = .ok () explicitlyClosed_raw_0 := rfl
def explicitlyClosed_machine_1 : Machine := framedSuccess explicitlyClosed_machine_0 explicitlyClosed_command_0 0 explicitlyClosed_raw_0
def explicitlyClosed_raw_1 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [], trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
    processes :=
      {
        processes :=
          [{ reference := 0, operatingSystem := 1, pid := 10 }, { reference := 1, operatingSystem := 1, pid := 11 }],
        environment := [], invocations := [], storage := [], readings := [], recoveries := [], trace := [] },
    version := 1, phases := [(0, CWE.DescriptorRuntime.Phase.initial), (1, CWE.DescriptorRuntime.Phase.initial)],
    slots := [], usedSlots := [(0, 7)],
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
    invocations := [], exposures := [], readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.forkChild 0 1, CWE.DescriptorRuntime.Input.execChild 1],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.close, CWE.DescriptorRuntime.Event.closed] }
theorem explicitlyClosed_step_1 : dispatch explicitlyClosed_prepared.process explicitlyClosed_prepared.context 1 explicitlyClosed_command_1 {explicitlyClosed_machine_1 with pending := [explicitlyClosed_command_2,explicitlyClosed_command_3], trace := explicitlyClosed_machine_1.trace ++ [.started 1 explicitlyClosed_command_1.kind]} = .ok () explicitlyClosed_raw_1 := rfl
def explicitlyClosed_machine_2 : Machine := framedSuccess explicitlyClosed_machine_1 explicitlyClosed_command_1 1 explicitlyClosed_raw_1
def explicitlyClosed_raw_2 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [], trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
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
    slots := [], usedSlots := [(0, 7)],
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
      [{ command := 2, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures := [], readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.close 0 7, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.execChild 1], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.close, CWE.DescriptorRuntime.Event.closed,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.close,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked] }
theorem explicitlyClosed_step_2 : dispatch explicitlyClosed_prepared.process explicitlyClosed_prepared.context 2 explicitlyClosed_command_2 {explicitlyClosed_machine_2 with pending := [explicitlyClosed_command_3], trace := explicitlyClosed_machine_2.trace ++ [.started 2 explicitlyClosed_command_2.kind]} = .ok () explicitlyClosed_raw_2 := rfl
def explicitlyClosed_machine_3 : Machine := framedSuccess explicitlyClosed_machine_2 explicitlyClosed_command_2 2 explicitlyClosed_raw_2
def explicitlyClosed_raw_3 : Machine :=
  {
    files :=
      {
        store :=
          [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
            { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.data [42] }],
        handles := [], trace := [CWE.FileInformationRuntime.Event.opened { number := 0, path := [10], node := 1 }] },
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
    slots := [], usedSlots := [(0, 7)],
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
      [{ command := 2, phase := CWE.DescriptorRuntime.Phase.forked,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 0, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } },
        { command := 3, phase := CWE.DescriptorRuntime.Phase.executed,
          parent := { reference := 0, operatingSystem := 1, pid := 10 },
          child := { reference := 1, operatingSystem := 1, pid := 11 },
          actual :=
            { occurrence := 1, process := { reference := 1, operatingSystem := 1, pid := 11 }, elements := [],
              visibility := [], knownKeys := Option.none } }],
    exposures := [], readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none },
        { index := 1, input := CWE.DescriptorRuntime.Input.close 0 7, beforeVersion := 1, afterVersion := 1,
          error := Option.none },
        { index := 2, input := CWE.DescriptorRuntime.Input.forkChild 0 1, beforeVersion := 1, afterVersion := 1,
          error := Option.none }],
    pending := [], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.close, CWE.DescriptorRuntime.Event.closed,
        CWE.DescriptorRuntime.Event.completed 1 CWE.DescriptorRuntime.InputKind.close,
        CWE.DescriptorRuntime.Event.started 2 CWE.DescriptorRuntime.InputKind.fork, CWE.DescriptorRuntime.Event.forked,
        CWE.DescriptorRuntime.Event.completed 2 CWE.DescriptorRuntime.InputKind.fork,
        CWE.DescriptorRuntime.Event.started 3 CWE.DescriptorRuntime.InputKind.exec,
        CWE.DescriptorRuntime.Event.executed] }
theorem explicitlyClosed_step_3 : dispatch explicitlyClosed_prepared.process explicitlyClosed_prepared.context 3 explicitlyClosed_command_3 {explicitlyClosed_machine_3 with pending := [], trace := explicitlyClosed_machine_3.trace ++ [.started 3 explicitlyClosed_command_3.kind]} = .ok () explicitlyClosed_raw_3 := rfl
def explicitlyClosed_machine_4 : Machine := framedSuccess explicitlyClosed_machine_3 explicitlyClosed_command_3 3 explicitlyClosed_raw_3
theorem explicitlyClosed_commands : explicitlyClosed_prepared.commands.zipIdx = [(explicitlyClosed_command_0,0),(explicitlyClosed_command_1,1),(explicitlyClosed_command_2,2),(explicitlyClosed_command_3,3)] := rfl
theorem explicitlyClosed_run : runIndexed explicitlyClosed_prepared.process explicitlyClosed_prepared.context explicitlyClosed_prepared.commands.zipIdx explicitlyClosed_machine_0 = explicitlyClosed_machine_4 := by
  rw [explicitlyClosed_commands]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl explicitlyClosed_step_0]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl explicitlyClosed_step_1]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl explicitlyClosed_step_2]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl explicitlyClosed_step_3]
  rfl
def explicitlyClosed_value : Evaluation := ⟨CWE.DescriptorExamples.explicitlyClosedRequest,.ok explicitlyClosed_machine_4,explicitlyClosed_machine_4.failure⟩
theorem explicitlyClosed_evaluate : evaluate CWE.DescriptorExamples.explicitlyClosedRequest = explicitlyClosed_value := by
  simp only [evaluate,explicitlyClosed_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.explicitlyClosedRequest (.ok machine) machine.failure) explicitlyClosed_run

end CWE.DescriptorStages
