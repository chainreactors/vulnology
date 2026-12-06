import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def unlink_prepared : Prepared :=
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
            CWE.DescriptorRuntime.Input.unsupported CWE.DescriptorRuntime.Unsupported.unlink,
            CWE.DescriptorRuntime.Input.forkChild 0 1],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
        CWE.DescriptorRuntime.Input.unsupported CWE.DescriptorRuntime.Unsupported.unlink,
        CWE.DescriptorRuntime.Input.forkChild 0 1] }
theorem unlink_prepare : prepare CWE.DescriptorExamples.unlinkRequest = .ok unlink_prepared := rfl
def unlink_machine_0 : Machine := unlink_prepared.machine
def unlink_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def unlink_command_1 : Input :=
  CWE.DescriptorRuntime.Input.unsupported CWE.DescriptorRuntime.Unsupported.unlink
def unlink_command_2 : Input :=
  CWE.DescriptorRuntime.Input.forkChild 0 1
def unlink_raw_0 : Machine :=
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
      [CWE.DescriptorRuntime.Input.unsupported CWE.DescriptorRuntime.Unsupported.unlink,
        CWE.DescriptorRuntime.Input.forkChild 0 1],
    failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened] }
theorem unlink_step_0 : dispatch unlink_prepared.process unlink_prepared.context 0 unlink_command_0 {unlink_machine_0 with pending := [unlink_command_1,unlink_command_2], trace := unlink_machine_0.trace ++ [.started 0 unlink_command_0.kind]} = .ok () unlink_raw_0 := rfl
def unlink_machine_1 : Machine := framedSuccess unlink_machine_0 unlink_command_0 0 unlink_raw_0
def unlink_raw_1 : Machine :=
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
    invocations := [], exposures := [], readings := [], writings := [],
    frames :=
      [{ index := 0,
          input :=
            CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.read)
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false }),
          beforeVersion := 0, afterVersion := 1, error := Option.none }],
    pending := [CWE.DescriptorRuntime.Input.forkChild 0 1], failureAt := Option.none, failure := Option.none,
    trace :=
      [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open, CWE.DescriptorRuntime.Event.opened,
        CWE.DescriptorRuntime.Event.completed 0 CWE.DescriptorRuntime.InputKind.open,
        CWE.DescriptorRuntime.Event.started 1 CWE.DescriptorRuntime.InputKind.unsupported] }
theorem unlink_step_1 : dispatch unlink_prepared.process unlink_prepared.context 1 unlink_command_1 {unlink_machine_1 with pending := [unlink_command_2], trace := unlink_machine_1.trace ++ [.started 1 unlink_command_1.kind]} = .error (CWE.DescriptorRuntime.Failure.unsupportedInput CWE.DescriptorRuntime.Unsupported.unlink) unlink_raw_1 := rfl
def unlink_machine_2 : Machine := framedFailure unlink_machine_1 unlink_command_1 1 (CWE.DescriptorRuntime.Failure.unsupportedInput CWE.DescriptorRuntime.Unsupported.unlink) unlink_raw_1
theorem unlink_commands : unlink_prepared.commands.zipIdx = [(unlink_command_0,0),(unlink_command_1,1),(unlink_command_2,2)] := rfl
theorem unlink_run : runIndexed unlink_prepared.process unlink_prepared.context unlink_prepared.commands.zipIdx unlink_machine_0 = unlink_machine_2 := by
  rw [unlink_commands]
  rw [runIndexed_success _ _ _ _ _ _ _ rfl unlink_step_0]
  exact runIndexed_failure _ _ _ _ _ _ _ _ rfl unlink_step_1
def unlink_value : Evaluation := ⟨CWE.DescriptorExamples.unlinkRequest,.ok unlink_machine_2,unlink_machine_2.failure⟩
theorem unlink_evaluate : evaluate CWE.DescriptorExamples.unlinkRequest = unlink_value := by
  simp only [evaluate,unlink_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.unlinkRequest (.ok machine) machine.failure) unlink_run

end CWE.DescriptorStages
