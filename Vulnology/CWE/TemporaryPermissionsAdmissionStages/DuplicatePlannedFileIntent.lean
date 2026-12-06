import Vulnology.CWE.TemporaryPermissionsExecutionStages
import Vulnology.CWE.TemporaryPermissionsAdmissionScenarios
import Vulnology.CWE.TemporaryPermissionsAdmissionStages.UnknownExposure

/-! Generated complete state candidates with ordinary kernel equations.
Regenerate through native/generators/temporary-permissions-admission-stage-generator.py.
Compiled candidate evaluation adds no axiom. -/
namespace CWE.TemporaryFileExecution.AdmissionStages
open CWE.TemporaryFileExecution
def duplicatePlannedFileIntent_store : CWE.FileInformationRuntime.Store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }]
def duplicatePlannedFileIntent_environment : Environment := {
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
                group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
          owner := Option.some 0, group := Option.some 0 })],
  memberships := [((1, 0), Bool.false)],
  fileIntent :=
    [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true),
      ((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true)],
  exposureIntent :=
    [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
      ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.false),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.true)] }
def duplicatePlannedFileIntent_state_0 : State := {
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
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 0, frames := [] }
theorem duplicatePlannedFileIntent_initial : initial duplicatePlannedFileIntent_store duplicatePlannedFileIntent_environment 0 CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent.creator CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent.observer = duplicatePlannedFileIntent_state_0 := rfl
def duplicatePlannedFileIntent_command_0 : Command := CWE.TemporaryFileExecution.Command.create
  { directory := [10], name := 20, id := 2, values := [99], group := Option.some 0,
    scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
    requested :=
      Option.some
        (CWE.TemporaryPermissions.RequestedMode.explicit
          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false } }),
    apiDefault := Option.none,
    umask :=
      Option.some
        { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
          group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
          other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } } }
def duplicatePlannedFileIntent_state_1 : State := {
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
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.true)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.create }] }
theorem duplicatePlannedFileIntent_step_0 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) duplicatePlannedFileIntent_command_0)) duplicatePlannedFileIntent_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.ambiguousFileIntent 1 2 CWE.TemporaryPermissions.ModeAction.read))), duplicatePlannedFileIntent_state_1) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def duplicatePlannedFileIntent_command_1 : Command := CWE.TemporaryFileExecution.Command.open [10, 20] 5 CWE.TemporaryFileExecution.OpenIntent.fileRead
def duplicatePlannedFileIntent_command_2 : Command := CWE.TemporaryFileExecution.Command.read 5
def duplicatePlannedFileIntent_command_3 : Command := CWE.TemporaryFileExecution.Command.open [10] 6 CWE.TemporaryFileExecution.OpenIntent.directoryList
def duplicatePlannedFileIntent_command_4 : Command := CWE.TemporaryFileExecution.Command.list 6
theorem duplicatePlannedFileIntent_commands : CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent.commands = [duplicatePlannedFileIntent_command_0,duplicatePlannedFileIntent_command_1,duplicatePlannedFileIntent_command_2,duplicatePlannedFileIntent_command_3,duplicatePlannedFileIntent_command_4] := rfl
theorem duplicatePlannedFileIntent_run : StateT.run (ExceptT.run (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent.commands)) duplicatePlannedFileIntent_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.ambiguousFileIntent 1 2 CWE.TemporaryPermissions.ModeAction.read))), duplicatePlannedFileIntent_state_1) := by
  rw [duplicatePlannedFileIntent_commands]
  exact program_using_cons_failure _ _ _ _ _ _ duplicatePlannedFileIntent_step_0
def duplicatePlannedFileIntent_value : Result := .ran (finish duplicatePlannedFileIntent_state_1 (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.ambiguousFileIntent 1 2 CWE.TemporaryPermissions.ModeAction.read))) (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.ambiguousFileIntent 1 2 CWE.TemporaryPermissions.ModeAction.read)))
theorem duplicatePlannedFileIntent_evaluate : canonicalEvaluate .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent = duplicatePlannedFileIntent_value := by
  exact canonical_evaluate_from_complete_execution .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.duplicatePlannedFileIntent duplicatePlannedFileIntent_store duplicatePlannedFileIntent_environment 0 (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.ambiguousFileIntent 1 2 CWE.TemporaryPermissions.ModeAction.read))) duplicatePlannedFileIntent_state_1 rfl rfl rfl (by
    rw [duplicatePlannedFileIntent_initial]
    exact duplicatePlannedFileIntent_run)

end CWE.TemporaryFileExecution.AdmissionStages
