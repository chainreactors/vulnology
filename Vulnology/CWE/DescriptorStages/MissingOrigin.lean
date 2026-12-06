import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
def missingOrigin_prepared : Prepared :=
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
        frames := [], pending := [CWE.DescriptorRuntime.Input.execChild 1, CWE.DescriptorRuntime.Input.read 0 7],
        failureAt := Option.none, failure := Option.none, trace := [] },
    commands := [CWE.DescriptorRuntime.Input.execChild 1, CWE.DescriptorRuntime.Input.read 0 7] }
theorem missingOrigin_prepare : prepare CWE.DescriptorExamples.missingOriginRequest = .ok missingOrigin_prepared := rfl
def missingOrigin_machine_0 : Machine := missingOrigin_prepared.machine
def missingOrigin_command_0 : Input :=
  CWE.DescriptorRuntime.Input.execChild 1
def missingOrigin_command_1 : Input :=
  CWE.DescriptorRuntime.Input.read 0 7
def missingOrigin_raw_0 : Machine :=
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
    frames := [], pending := [CWE.DescriptorRuntime.Input.read 0 7], failureAt := Option.none, failure := Option.none,
    trace := [CWE.DescriptorRuntime.Event.started 0 CWE.DescriptorRuntime.InputKind.exec] }
theorem missingOrigin_step_0 : dispatch missingOrigin_prepared.process missingOrigin_prepared.context 0 missingOrigin_command_0 {missingOrigin_machine_0 with pending := [missingOrigin_command_1], trace := missingOrigin_machine_0.trace ++ [.started 0 missingOrigin_command_0.kind]} = .error (CWE.DescriptorRuntime.Failure.missingChildOrigin) missingOrigin_raw_0 := rfl
def missingOrigin_machine_1 : Machine := framedFailure missingOrigin_machine_0 missingOrigin_command_0 0 (CWE.DescriptorRuntime.Failure.missingChildOrigin) missingOrigin_raw_0
theorem missingOrigin_commands : missingOrigin_prepared.commands.zipIdx = [(missingOrigin_command_0,0),(missingOrigin_command_1,1)] := rfl
theorem missingOrigin_run : runIndexed missingOrigin_prepared.process missingOrigin_prepared.context missingOrigin_prepared.commands.zipIdx missingOrigin_machine_0 = missingOrigin_machine_1 := by
  rw [missingOrigin_commands]
  exact runIndexed_failure _ _ _ _ _ _ _ _ rfl missingOrigin_step_0
def missingOrigin_value : Evaluation := ⟨CWE.DescriptorExamples.missingOriginRequest,.ok missingOrigin_machine_1,missingOrigin_machine_1.failure⟩
theorem missingOrigin_evaluate : evaluate CWE.DescriptorExamples.missingOriginRequest = missingOrigin_value := by
  simp only [evaluate,missingOrigin_prepare]
  exact congrArg (fun machine : Machine => Evaluation.mk CWE.DescriptorExamples.missingOriginRequest (.ok machine) machine.failure) missingOrigin_run

end CWE.DescriptorStages
