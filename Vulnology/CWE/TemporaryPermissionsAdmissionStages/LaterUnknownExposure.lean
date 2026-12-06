import Vulnology.CWE.TemporaryPermissionsExecutionStages
import Vulnology.CWE.TemporaryPermissionsAdmissionScenarios
import Vulnology.CWE.TemporaryPermissionsAdmissionStages.DuplicatePlannedFileIntent

/-! Generated complete state candidates with ordinary kernel equations.
Regenerate through native/generators/temporary-permissions-admission-stage-generator.py.
Compiled candidate evaluation adds no axiom. -/
namespace CWE.TemporaryFileExecution.AdmissionStages
open CWE.TemporaryFileExecution
def laterUnknownExposure_store : CWE.FileInformationRuntime.Store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }]
def laterUnknownExposure_environment : Environment := {
  routes :=
    [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct),
      ([10, 20], CWE.FileInformationRuntime.Route.direct)],
  controls :=
    [(0,
        { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
          mode :=
            Option.some
              { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
          owner := Option.some 0, group := Option.some 0 }),
      (1,
        { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
          mode :=
            Option.some
              { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
          owner := Option.some 0, group := Option.some 0 })],
  memberships := [((1, 0), Bool.false)],
  fileIntent :=
    [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
      ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
  exposureIntent := [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true)] }
def laterUnknownExposure_state_0 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }],
      handles := [], trace := [] },
  environment :=
    {
      routes :=
        [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct),
          ([10, 20], CWE.FileInformationRuntime.Route.direct)],
      controls :=
        [(0,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
              owner := Option.some 0, group := Option.some 0 }),
          (1,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                    other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent := [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true)] },
  version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 0, frames := [] }
theorem laterUnknownExposure_initial : initial laterUnknownExposure_store laterUnknownExposure_environment 0 CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure.creator CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure.observer = laterUnknownExposure_state_0 := rfl
def laterUnknownExposure_command_0 : Command := CWE.TemporaryFileExecution.Command.create
  { directory := [10], name := 20, id := 2, values := [99], group := Option.some 0,
    scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
    requested :=
      Option.some
        (CWE.TemporaryPermissions.RequestedMode.explicit
          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
            group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
            other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } }),
    apiDefault := Option.none,
    umask :=
      Option.some
        { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
          group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
          other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } } }
def laterUnknownExposure_state_1 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }],
      handles := [], trace := [] },
  environment :=
    {
      routes :=
        [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct),
          ([10, 20], CWE.FileInformationRuntime.Route.direct)],
      controls :=
        [(0,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
              owner := Option.some 0, group := Option.some 0 }),
          (1,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                    group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                    other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent := [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true)] },
  version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 0,
  frames :=
    [{ number := 0, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory }],
                handles := [], trace := [] },
            environment :=
              {
                routes :=
                  [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct),
                    ([10, 20], CWE.FileInformationRuntime.Route.direct)],
                controls :=
                  [(0,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 }),
                    (1,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent := [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true)] },
            version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.create },
      { number := 1, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory }],
                handles := [], trace := [] },
            environment :=
              {
                routes :=
                  [([], CWE.FileInformationRuntime.Route.direct), ([10], CWE.FileInformationRuntime.Route.direct),
                    ([10, 20], CWE.FileInformationRuntime.Route.direct)],
                controls :=
                  [(0,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 }),
                    (1,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent := [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true)] },
            version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) }] }
theorem laterUnknownExposure_step_0 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) laterUnknownExposure_command_0)) laterUnknownExposure_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.unknownExposureIntent 0 2
    CWE.TemporaryPermissions.TemporaryFileExposure.existence))), laterUnknownExposure_state_1) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def laterUnknownExposure_command_1 : Command := CWE.TemporaryFileExecution.Command.open [10, 20] 5 CWE.TemporaryFileExecution.OpenIntent.fileRead
def laterUnknownExposure_command_2 : Command := CWE.TemporaryFileExecution.Command.read 5
def laterUnknownExposure_command_3 : Command := CWE.TemporaryFileExecution.Command.open [10] 6 CWE.TemporaryFileExecution.OpenIntent.directoryList
def laterUnknownExposure_command_4 : Command := CWE.TemporaryFileExecution.Command.list 6
theorem laterUnknownExposure_commands : CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure.commands = [laterUnknownExposure_command_0,laterUnknownExposure_command_1,laterUnknownExposure_command_2,laterUnknownExposure_command_3,laterUnknownExposure_command_4] := rfl
theorem laterUnknownExposure_run : StateT.run (ExceptT.run (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure.commands)) laterUnknownExposure_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.unknownExposureIntent 0 2
    CWE.TemporaryPermissions.TemporaryFileExposure.existence))), laterUnknownExposure_state_1) := by
  rw [laterUnknownExposure_commands]
  exact program_using_cons_failure _ _ _ _ _ _ laterUnknownExposure_step_0
def laterUnknownExposure_value : Result := .ran (finish laterUnknownExposure_state_1 (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.unknownExposureIntent 0 2
    CWE.TemporaryPermissions.TemporaryFileExposure.existence))) (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.unknownExposureIntent 0 2
    CWE.TemporaryPermissions.TemporaryFileExposure.existence)))
theorem laterUnknownExposure_evaluate : canonicalEvaluate .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure = laterUnknownExposure_value := by
  exact canonical_evaluate_from_complete_execution .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.laterUnknownExposure laterUnknownExposure_store laterUnknownExposure_environment 0 (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.unknownExposureIntent 0 2
    CWE.TemporaryPermissions.TemporaryFileExposure.existence))) laterUnknownExposure_state_1 rfl rfl rfl (by
    rw [laterUnknownExposure_initial]
    exact laterUnknownExposure_run)

end CWE.TemporaryFileExecution.AdmissionStages
