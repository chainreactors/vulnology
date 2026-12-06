import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def sameProcess_prepared : Prepared :=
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
        frames := [], pending := [CWE.DescriptorRuntime.Input.forkChild 0 0, CWE.DescriptorRuntime.Input.execChild 0],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands := [CWE.DescriptorRuntime.Input.forkChild 0 0, CWE.DescriptorRuntime.Input.execChild 0] }
theorem sameProcess_prepare : prepare CWE.DescriptorExamples.sameProcessRequest = .ok sameProcess_prepared := rfl
def sameProcess_machine_0 : Machine := sameProcess_prepared.machine
def sameProcess_command_0 : Input :=
  CWE.DescriptorRuntime.Input.forkChild 0 0
def sameProcess_command_1 : Input :=
  CWE.DescriptorRuntime.Input.execChild 0
def sameProcess_raw_0 : Machine :=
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
    frames := [], pending := [CWE.DescriptorRuntime.Input.execChild 0], failureAt := Option.none, failure := Option.none,
    trace := [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.fork] }
theorem sameProcess_step_0 : dispatch sameProcess_prepared.process sameProcess_prepared.context 0 sameProcess_command_0 {sameProcess_machine_0 with pending := [sameProcess_command_1], trace := sameProcess_machine_0.trace ++ [.started 0 sameProcess_command_0.kind]} = .error (CWE.DescriptorRuntime.Failure.sameProcess) sameProcess_raw_0 := rfl
def sameProcess_machine_1 : Machine := framedFailure sameProcess_machine_0 sameProcess_command_0 0 (CWE.DescriptorRuntime.Failure.sameProcess) sameProcess_raw_0
theorem sameProcess_commands : sameProcess_prepared.commands.zipIdx = [(sameProcess_command_0,0),(sameProcess_command_1,1)] := rfl
theorem sameProcess_run : runIndexed sameProcess_prepared.process sameProcess_prepared.context sameProcess_prepared.commands.zipIdx sameProcess_machine_0 = sameProcess_machine_1 := by
  rw [sameProcess_commands]
  exact runIndexed_failure _ _ _ _ _ _ _ _ rfl sameProcess_step_0
def sameProcess_value : Evaluation := ⟨CWE.DescriptorExamples.sameProcessRequest,.ok sameProcess_machine_1,sameProcess_machine_1.failure⟩
theorem sameProcess_evaluate : evaluate CWE.DescriptorExamples.sameProcessRequest = sameProcess_value := by
  simp only [evaluate,sameProcess_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.sameProcessRequest (.ok machine) machine.failure) sameProcess_run

end CWE.DescriptorStages
