import Vulnology.CWE.TemporaryPermissionsExecutionStages
import Vulnology.CWE.TemporaryPermissionsAdmissionScenarios
import Vulnology.CWE.TemporaryPermissionsAdmissionStages.PublicApproved

/-! Generated complete state candidates with ordinary kernel equations.
Regenerate through native/generators/temporary-permissions-admission-stage-generator.py.
Compiled candidate evaluation adds no axiom. -/
namespace CWE.TemporaryFileExecution.AdmissionStages
open CWE.TemporaryFileExecution
def privateAncestorGrant_store : CWE.FileInformationRuntime.Store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }]
def privateAncestorGrant_environment : Environment := {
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
    [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
      ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
  exposureIntent :=
    [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
      ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.false),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.true)] }
def privateAncestorGrant_state_0 : State := {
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
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 0, frames := [] }
theorem privateAncestorGrant_initial : initial privateAncestorGrant_store privateAncestorGrant_environment 0 CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant.creator CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant.observer = privateAncestorGrant_state_0 := rfl
def privateAncestorGrant_command_0 : Command := CWE.TemporaryFileExecution.Command.create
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
def privateAncestorGrant_state_1 : State := {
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
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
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
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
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
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.fileGrant 1 2
              CWE.TemporaryPermissions.PrincipalClass.other
              { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.false },
                other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.false } }
              CWE.TemporaryPermissions.ModeAction.read Bool.false) }] }
theorem privateAncestorGrant_step_0 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) privateAncestorGrant_command_0)) privateAncestorGrant_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.admission
  (CWE.TemporaryFileExecution.AdmissionFailure.unintendedFileGrant 1 2 CWE.TemporaryPermissions.ModeAction.read))), privateAncestorGrant_state_1) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def privateAncestorGrant_command_1 : Command := CWE.TemporaryFileExecution.Command.open [10, 20] 5 CWE.TemporaryFileExecution.OpenIntent.fileRead
def privateAncestorGrant_command_2 : Command := CWE.TemporaryFileExecution.Command.read 5
def privateAncestorGrant_command_3 : Command := CWE.TemporaryFileExecution.Command.open [10] 6 CWE.TemporaryFileExecution.OpenIntent.directoryList
def privateAncestorGrant_command_4 : Command := CWE.TemporaryFileExecution.Command.list 6
theorem privateAncestorGrant_commands : CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant.commands = [privateAncestorGrant_command_0,privateAncestorGrant_command_1,privateAncestorGrant_command_2,privateAncestorGrant_command_3,privateAncestorGrant_command_4] := rfl
theorem privateAncestorGrant_run : StateT.run (ExceptT.run (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant.commands)) privateAncestorGrant_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.admission
  (CWE.TemporaryFileExecution.AdmissionFailure.unintendedFileGrant 1 2 CWE.TemporaryPermissions.ModeAction.read))), privateAncestorGrant_state_1) := by
  rw [privateAncestorGrant_commands]
  exact program_using_cons_failure _ _ _ _ _ _ privateAncestorGrant_step_0
def privateAncestorGrant_value : Result := .ran (finish privateAncestorGrant_state_1 (CWE.TemporaryFileExecution.Failure.admission
  (CWE.TemporaryFileExecution.AdmissionFailure.unintendedFileGrant 1 2 CWE.TemporaryPermissions.ModeAction.read))) (.error (CWE.TemporaryFileExecution.Failure.admission
  (CWE.TemporaryFileExecution.AdmissionFailure.unintendedFileGrant 1 2 CWE.TemporaryPermissions.ModeAction.read)))
theorem privateAncestorGrant_evaluate : canonicalEvaluate .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant = privateAncestorGrant_value := by
  exact canonical_evaluate_from_complete_execution .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.privateAncestorGrant privateAncestorGrant_store privateAncestorGrant_environment 0 (.error (CWE.TemporaryFileExecution.Failure.admission
  (CWE.TemporaryFileExecution.AdmissionFailure.unintendedFileGrant 1 2 CWE.TemporaryPermissions.ModeAction.read))) privateAncestorGrant_state_1 rfl rfl rfl (by
    rw [privateAncestorGrant_initial]
    exact privateAncestorGrant_run)

end CWE.TemporaryFileExecution.AdmissionStages
