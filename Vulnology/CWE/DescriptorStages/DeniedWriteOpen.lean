import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def deniedWriteOpen_prepared : Prepared :=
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
        writeAuthority := Option.some [((0, [10]), Bool.false)],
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
              (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands :=
      [CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
          (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })] }
theorem deniedWriteOpen_prepare : prepare CWE.DescriptorExamples.deniedWriteOpenRequest = .ok deniedWriteOpen_prepared := rfl
def deniedWriteOpen_machine_0 : Machine := deniedWriteOpen_prepared.machine
def deniedWriteOpen_command_0 : Input :=
  CWE.DescriptorRuntime.Input.open 0 [10] 7 (Option.some CWE.DescriptorRuntime.Mode.write)
    (Option.some { closeOnFork := Bool.false, closeOnExec := Bool.false })
def deniedWriteOpen_raw_0 : Machine :=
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
    frames := [], pending := [], failureAt := Option.none, failure := Option.none,
    trace := [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.open] }
theorem deniedWriteOpen_step_0 : dispatch deniedWriteOpen_prepared.process deniedWriteOpen_prepared.context 0 deniedWriteOpen_command_0 {deniedWriteOpen_machine_0 with pending := [], trace := deniedWriteOpen_machine_0.trace ++ [.started 0 deniedWriteOpen_command_0.kind]} = .error (CWE.DescriptorRuntime.Failure.writeDenied) deniedWriteOpen_raw_0 := rfl
def deniedWriteOpen_machine_1 : Machine := framedFailure deniedWriteOpen_machine_0 deniedWriteOpen_command_0 0 (CWE.DescriptorRuntime.Failure.writeDenied) deniedWriteOpen_raw_0
theorem deniedWriteOpen_commands : deniedWriteOpen_prepared.commands.zipIdx = [(deniedWriteOpen_command_0,0)] := rfl
theorem deniedWriteOpen_run : runIndexed deniedWriteOpen_prepared.process deniedWriteOpen_prepared.context deniedWriteOpen_prepared.commands.zipIdx deniedWriteOpen_machine_0 = deniedWriteOpen_machine_1 := by
  rw [deniedWriteOpen_commands]
  exact runIndexed_failure _ _ _ _ _ _ _ _ rfl deniedWriteOpen_step_0
def deniedWriteOpen_value : Evaluation := ⟨CWE.DescriptorExamples.deniedWriteOpenRequest,.ok deniedWriteOpen_machine_1,deniedWriteOpen_machine_1.failure⟩
theorem deniedWriteOpen_evaluate : evaluate CWE.DescriptorExamples.deniedWriteOpenRequest = deniedWriteOpen_value := by
  simp only [evaluate,deniedWriteOpen_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.deniedWriteOpenRequest (.ok machine) machine.failure) deniedWriteOpen_run

end CWE.DescriptorStages
