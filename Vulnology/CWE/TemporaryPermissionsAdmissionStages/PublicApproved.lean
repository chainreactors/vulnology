import Vulnology.CWE.TemporaryPermissionsExecutionStages
import Vulnology.CWE.TemporaryPermissionsAdmissionScenarios
import Vulnology.CWE.TemporaryPermissionsAdmissionStages.PublicForbidden

/-! Generated complete state candidates with ordinary kernel equations.
Regenerate through native/generators/temporary-permissions-admission-stage-generator.py.
Compiled candidate evaluation adds no axiom. -/
namespace CWE.TemporaryFileExecution.AdmissionStages
open CWE.TemporaryFileExecution
def publicApproved_store : CWE.FileInformationRuntime.Store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }]
def publicApproved_environment : Environment := {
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
  exposureIntent :=
    [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
      ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.false),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
      ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
        Bool.true)] }
def publicApproved_state_0 : State := {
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
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 0, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 0, frames := [] }
theorem publicApproved_initial : initial publicApproved_store publicApproved_environment 0 CWE.TemporaryFileExecution.AdmissionExamples.publicApproved.creator CWE.TemporaryFileExecution.AdmissionExamples.publicApproved.observer = publicApproved_state_0 := rfl
def publicApproved_command_0 : Command := CWE.TemporaryFileExecution.Command.create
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
def publicApproved_state_1 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
      handles := [],
      trace :=
        [CWE.FileInformationRuntime.Event.listed 1
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
              owner := Option.some 0, group := Option.some 0 }),
          (2,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 1,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 2, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 3, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              (CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read)
              Bool.true) },
      { number := 4, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.created 0 0
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { origin := CWE.TemporaryPermissions.ModeOrigin.explicit,
              requested :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              umask :=
                { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } },
              effective :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } } } },
      { number := 5, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed
            (CWE.TemporaryFileExecution.OperationOrigin.creationProbe CWE.TemporaryFileExecution.Probe.parentDiscovery)
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 1, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 6, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 5, actor := 1,
              directoryPermission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } },
      { number := 7, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 2 CWE.TemporaryPermissions.ModeAction.read) }] }
theorem publicApproved_step_0 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) publicApproved_command_0)) publicApproved_state_0 = ((.ok ()), publicApproved_state_1) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def publicApproved_command_1 : Command := CWE.TemporaryFileExecution.Command.open [10, 20] 5 CWE.TemporaryFileExecution.OpenIntent.fileRead
def publicApproved_state_2 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
      handles := [{ number := 5, path := [10, 20], node := 2 }],
      trace :=
        [CWE.FileInformationRuntime.Event.listed 1
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
          CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
              owner := Option.some 0, group := Option.some 0 }),
          (2,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 2,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 2, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 3, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              (CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read)
              Bool.true) },
      { number := 4, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.created 0 0
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { origin := CWE.TemporaryPermissions.ModeOrigin.explicit,
              requested :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              umask :=
                { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } },
              effective :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } } } },
      { number := 5, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed
            (CWE.TemporaryFileExecution.OperationOrigin.creationProbe CWE.TemporaryFileExecution.Probe.parentDiscovery)
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 1, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 6, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 5, actor := 1,
              directoryPermission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } },
      { number := 7, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 2 CWE.TemporaryPermissions.ModeAction.read) },
      { number := 8, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 9, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { number := 5, path := [10, 20], node := 2 } CWE.TemporaryFileExecution.OpenIntent.fileRead
            (Option.some 4) }] }
theorem publicApproved_step_1 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) publicApproved_command_1)) publicApproved_state_1 = ((.ok ()), publicApproved_state_2) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def publicApproved_command_2 : Command := CWE.TemporaryFileExecution.Command.read 5
def publicApproved_state_3 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
      handles := [{ number := 5, path := [10, 20], node := 2 }],
      trace :=
        [CWE.FileInformationRuntime.Event.listed 1
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
          CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
          CWE.FileInformationRuntime.Event.read 0
            { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
              owner := Option.some 0, group := Option.some 0 }),
          (2,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 3,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 2, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 3, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              (CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read)
              Bool.true) },
      { number := 4, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.created 0 0
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { origin := CWE.TemporaryPermissions.ModeOrigin.explicit,
              requested :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              umask :=
                { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } },
              effective :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } } } },
      { number := 5, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed
            (CWE.TemporaryFileExecution.OperationOrigin.creationProbe CWE.TemporaryFileExecution.Probe.parentDiscovery)
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 1, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 6, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 5, actor := 1,
              directoryPermission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } },
      { number := 7, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 2 CWE.TemporaryPermissions.ModeAction.read) },
      { number := 8, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 9, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { number := 5, path := [10, 20], node := 2 } CWE.TemporaryFileExecution.OpenIntent.fileRead
            (Option.some 4) },
      { number := 10, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.read },
      { number := 11, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.read CWE.TemporaryFileExecution.OperationOrigin.source
            {
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } },
                  {
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [10],
                        node :=
                          { id := 1, parent := Option.some 0, name := 10,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 1, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 0, node := 2, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                      group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                      other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] } } },
      { number := 12, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 11, actor := 0,
              directoryPermission :=
                { actor := 0, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true },
              exposure :=
                CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read,
              intended := Bool.true } }] }
theorem publicApproved_step_2 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) publicApproved_command_2)) publicApproved_state_2 = ((.ok ()), publicApproved_state_3) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def publicApproved_command_3 : Command := CWE.TemporaryFileExecution.Command.open [10] 6 CWE.TemporaryFileExecution.OpenIntent.directoryList
def publicApproved_state_4 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
      handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
      trace :=
        [CWE.FileInformationRuntime.Event.listed 1
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
          CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
          CWE.FileInformationRuntime.Event.read 0
            { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
          CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 }] },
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
              owner := Option.some 0, group := Option.some 0 }),
          (2,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 4,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 2, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 3, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              (CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read)
              Bool.true) },
      { number := 4, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.created 0 0
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { origin := CWE.TemporaryPermissions.ModeOrigin.explicit,
              requested :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              umask :=
                { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } },
              effective :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } } } },
      { number := 5, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed
            (CWE.TemporaryFileExecution.OperationOrigin.creationProbe CWE.TemporaryFileExecution.Probe.parentDiscovery)
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 1, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 6, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 5, actor := 1,
              directoryPermission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } },
      { number := 7, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 2 CWE.TemporaryPermissions.ModeAction.read) },
      { number := 8, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 9, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { number := 5, path := [10, 20], node := 2 } CWE.TemporaryFileExecution.OpenIntent.fileRead
            (Option.some 4) },
      { number := 10, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.read },
      { number := 11, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.read CWE.TemporaryFileExecution.OperationOrigin.source
            {
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } },
                  {
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [10],
                        node :=
                          { id := 1, parent := Option.some 0, name := 10,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 1, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 0, node := 2, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                      group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                      other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] } } },
      { number := 12, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 11, actor := 0,
              directoryPermission :=
                { actor := 0, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true },
              exposure :=
                CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read,
              intended := Bool.true } },
      { number := 13, command := 3,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 14, command := 3,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
                    CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { number := 6, path := [10], node := 1 } CWE.TemporaryFileExecution.OpenIntent.directoryList
            Option.none }] }
theorem publicApproved_step_3 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) publicApproved_command_3)) publicApproved_state_3 = ((.ok ()), publicApproved_state_4) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def publicApproved_command_4 : Command := CWE.TemporaryFileExecution.Command.list 6
def publicApproved_state_5 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
      handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
      trace :=
        [CWE.FileInformationRuntime.Event.listed 1
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
          CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
          CWE.FileInformationRuntime.Event.read 0
            { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
          CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 },
          CWE.FileInformationRuntime.Event.listed 0
            { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
              owner := Option.some 0, group := Option.some 0 }),
          (2,
            { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
              mode :=
                Option.some
                  { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                    group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                    other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              owner := Option.some 0, group := Option.some 0 })],
      memberships := [((1, 0), Bool.false)],
      fileIntent :=
        [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
      exposureIntent :=
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1, commandIndex := 5,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
                              group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                              other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 1 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 2, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              CWE.TemporaryPermissions.TemporaryFileExposure.existence Bool.true) },
      { number := 3, command := 0,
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
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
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
            (CWE.TemporaryFileExecution.ProspectiveObservation.exposure 0 2 1
              (CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read)
              Bool.true) },
      { number := 4, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.created 0 0
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { origin := CWE.TemporaryPermissions.ModeOrigin.explicit,
              requested :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
              umask :=
                { owner := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.true, searchOrExecute := Bool.false } },
              effective :=
                { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                  group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                  other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } } } },
      { number := 5, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed
            (CWE.TemporaryFileExecution.OperationOrigin.creationProbe CWE.TemporaryFileExecution.Probe.parentDiscovery)
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 1, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 6, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 5, actor := 1,
              directoryPermission :=
                { actor := 1, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.other,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } },
      { number := 7, command := 0,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 2 CWE.TemporaryPermissions.ModeAction.read) },
      { number := 8, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 9, command := 1,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10, 20],
              node :=
                { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] } }
            { number := 5, path := [10, 20], node := 2 } CWE.TemporaryFileExecution.OpenIntent.fileRead
            (Option.some 4) },
      { number := 10, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.read },
      { number := 11, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.read CWE.TemporaryFileExecution.OperationOrigin.source
            {
              resource :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } },
                  {
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [10],
                        node :=
                          { id := 1, parent := Option.some 0, name := 10,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 1, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 0, node := 2, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                      group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                      other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] } } },
      { number := 12, command := 2,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 11, actor := 0,
              directoryPermission :=
                { actor := 0, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true },
              exposure :=
                CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read,
              intended := Bool.true } },
      { number := 13, command := 3,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open },
      { number := 14, command := 3,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
                    CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.opened
            { version := 1,
              snapshot :=
                [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                  { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
              path := [10],
              node :=
                { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory } }
            { number := 6, path := [10], node := 1 } CWE.TemporaryFileExecution.OpenIntent.directoryList Option.none },
      { number := 15, command := 4,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
                    CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.list },
      { number := 16, command := 4,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
                    CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 },
                    CWE.FileInformationRuntime.Event.listed 0
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.listed CWE.TemporaryFileExecution.OperationOrigin.source
            {
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              ancestors :=
                [{
                    resource :=
                      { version := 1,
                        snapshot :=
                          [{ id := 0, parent := Option.none, name := 0,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 1, parent := Option.some 0, name := 10,
                              body := CWE.FileInformationRuntime.Body.directory },
                            { id := 2, parent := Option.some 1, name := 20,
                              body := CWE.FileInformationRuntime.Body.data [99] }],
                        path := [],
                        node :=
                          { id := 0, parent := Option.none, name := 0,
                            body := CWE.FileInformationRuntime.Body.directory } },
                    permission :=
                      { actor := 0, node := 0, owner := 0,
                        principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                        mode :=
                          { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            group := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                            other := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true } },
                        action := CWE.TemporaryPermissions.ModeAction.searchOrExecute, granted := Bool.true } }],
              permission :=
                { actor := 0, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              artifact := { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] } } },
      { number := 17, command := 4,
        snapshot :=
          {
            files :=
              {
                store :=
                  [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] }],
                handles := [{ number := 5, path := [10, 20], node := 2 }, { number := 6, path := [10], node := 1 }],
                trace :=
                  [CWE.FileInformationRuntime.Event.listed 1
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] },
                    CWE.FileInformationRuntime.Event.opened { number := 5, path := [10, 20], node := 2 },
                    CWE.FileInformationRuntime.Event.read 0
                      { path := [10, 20], body := CWE.FileInformationRuntime.Body.data [99], values := [99] },
                    CWE.FileInformationRuntime.Event.opened { number := 6, path := [10], node := 1 },
                    CWE.FileInformationRuntime.Event.listed 0
                      { path := [10], body := CWE.FileInformationRuntime.Body.directory, values := [20] }] },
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
                        owner := Option.some 0, group := Option.some 0 }),
                    (2,
                      { scheme := Option.some CWE.TemporaryPermissions.ControlScheme.modeBits,
                        mode :=
                          Option.some
                            { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.false },
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
                        owner := Option.some 0, group := Option.some 0 })],
                memberships := [((1, 0), Bool.false)],
                fileIntent :=
                  [((1, 2, CWE.TemporaryPermissions.ModeAction.read), Bool.false),
                    ((1, 2, CWE.TemporaryPermissions.ModeAction.write), Bool.false)],
                exposureIntent :=
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 0, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.exposed
            {
              file :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10, 20],
                  node :=
                    { id := 2, parent := Option.some 1, name := 20,
                      body := CWE.FileInformationRuntime.Body.data [99] } },
              directory :=
                { version := 1,
                  snapshot :=
                    [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
                      { id := 1, parent := Option.some 0, name := 10,
                        body := CWE.FileInformationRuntime.Body.directory },
                      { id := 2, parent := Option.some 1, name := 20,
                        body := CWE.FileInformationRuntime.Body.data [99] }],
                  path := [10],
                  node :=
                    { id := 1, parent := Option.some 0, name := 10,
                      body := CWE.FileInformationRuntime.Body.directory } },
              creationFrame := 4, operationFrame := 16, actor := 0,
              directoryPermission :=
                { actor := 0, node := 1, owner := 0, principalClass := CWE.TemporaryPermissions.PrincipalClass.owner,
                  mode :=
                    { owner := { read := Bool.true, write := Bool.true, searchOrExecute := Bool.true },
                      group := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true },
                      other := { read := Bool.true, write := Bool.false, searchOrExecute := Bool.true } },
                  action := CWE.TemporaryPermissions.ModeAction.read, granted := Bool.true },
              exposure := CWE.TemporaryPermissions.TemporaryFileExposure.existence, intended := Bool.true } }] }
theorem publicApproved_step_4 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) publicApproved_command_4)) publicApproved_state_4 = ((.ok ()), publicApproved_state_5) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
theorem publicApproved_commands : CWE.TemporaryFileExecution.AdmissionExamples.publicApproved.commands = [publicApproved_command_0,publicApproved_command_1,publicApproved_command_2,publicApproved_command_3,publicApproved_command_4] := rfl
theorem publicApproved_run : StateT.run (ExceptT.run (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) CWE.TemporaryFileExecution.AdmissionExamples.publicApproved.commands)) publicApproved_state_0 = ((.ok ()), publicApproved_state_5) := by
  rw [publicApproved_commands]
  rw [program_using_cons_success _ _ _ _ _ publicApproved_step_0]
  rw [program_using_cons_success _ _ _ _ _ publicApproved_step_1]
  rw [program_using_cons_success _ _ _ _ _ publicApproved_step_2]
  rw [program_using_cons_success _ _ _ _ _ publicApproved_step_3]
  rw [program_using_cons_success _ _ _ _ _ publicApproved_step_4]
  exact program_using_nil _ _
def publicApproved_value : Result := .ran publicApproved_state_5 .done
theorem publicApproved_evaluate : canonicalEvaluate .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.publicApproved = publicApproved_value := by
  exact canonical_evaluate_from_complete_execution .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.publicApproved publicApproved_store publicApproved_environment 0 (.ok ()) publicApproved_state_5 rfl rfl rfl (by
    rw [publicApproved_initial]
    exact publicApproved_run)

end CWE.TemporaryFileExecution.AdmissionStages
