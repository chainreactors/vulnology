import Vulnology.CWE.TemporaryPermissionsExecutionStages
import Vulnology.CWE.TemporaryPermissionsAdmissionScenarios
import Vulnology.CWE.TemporaryPermissionsAdmissionStages.PartialRequest

/-! Generated complete state candidates with ordinary kernel equations.
Regenerate through native/generators/temporary-permissions-admission-stage-generator.py.
Compiled candidate evaluation adds no axiom. -/
namespace CWE.TemporaryFileExecution.AdmissionStages
open CWE.TemporaryFileExecution
def sourceIsObserver_store : CWE.FileInformationRuntime.Store := [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
  { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory }]
def sourceIsObserver_environment : Environment := {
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
def sourceIsObserver_state_0 : State := {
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
  version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1, commandIndex := 0, frames := [] }
theorem sourceIsObserver_initial : initial sourceIsObserver_store sourceIsObserver_environment 1 CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver.creator CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver.observer = sourceIsObserver_state_0 := rfl
def sourceIsObserver_command_0 : Command := CWE.TemporaryFileExecution.Command.create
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
def sourceIsObserver_state_1 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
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
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1, commandIndex := 1,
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.parentBlocked 1
              CWE.TemporaryFileExecution.Probe.parentDiscovery
              (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.read)) },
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.parentBlocked 1 CWE.TemporaryFileExecution.Probe.fileRead
              (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1
                CWE.TemporaryPermissions.ModeAction.searchOrExecute)) },
      { number := 3, command := 0,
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.parentDiscovery
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.read) },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1
              CWE.TemporaryPermissions.ModeAction.searchOrExecute) }] }
theorem sourceIsObserver_step_0 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) sourceIsObserver_command_0)) sourceIsObserver_state_0 = ((.ok ()), sourceIsObserver_state_1) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def sourceIsObserver_command_1 : Command := CWE.TemporaryFileExecution.Command.open [10, 20] 5 CWE.TemporaryFileExecution.OpenIntent.fileRead
def sourceIsObserver_state_2 : State := {
  files :=
    {
      store :=
        [{ id := 0, parent := Option.none, name := 0, body := CWE.FileInformationRuntime.Body.directory },
          { id := 1, parent := Option.some 0, name := 10, body := CWE.FileInformationRuntime.Body.directory },
          { id := 2, parent := Option.some 1, name := 20, body := CWE.FileInformationRuntime.Body.data [99] }],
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
        [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
          ((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.false),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
          ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
            Bool.true)] },
  version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1, commandIndex := 1,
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.parentBlocked 1
              CWE.TemporaryFileExecution.Probe.parentDiscovery
              (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.read)) },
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
            version := 0, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.planned
            (CWE.TemporaryFileExecution.ProspectiveObservation.parentBlocked 1 CWE.TemporaryFileExecution.Probe.fileRead
              (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1
                CWE.TemporaryPermissions.ModeAction.searchOrExecute)) },
      { number := 3, command := 0,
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.parentDiscovery
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.read) },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect :=
          CWE.TemporaryFileExecution.Effect.blocked CWE.TemporaryFileExecution.Probe.fileRead
            (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute) },
      { number := 6, command := 1,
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
                              group := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false },
                              other := { read := Bool.false, write := Bool.false, searchOrExecute := Bool.false } },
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
                  [((1, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.false),
                    ((1, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.false),
                    ((0, 2, CWE.TemporaryPermissions.TemporaryFileExposure.existence), Bool.true),
                    ((0, 2,
                        CWE.TemporaryPermissions.TemporaryFileExposure.access CWE.TemporaryPermissions.ModeAction.read),
                      Bool.true)] },
            version := 1, actor := 1, creator := Option.some 0, observer := Option.some 1 },
        effect := CWE.TemporaryFileExecution.Effect.attempt CWE.TemporaryFileExecution.CommandKind.open }] }
theorem sourceIsObserver_step_1 : StateT.run (ExceptT.run (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) sourceIsObserver_command_1)) sourceIsObserver_state_1 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute))), sourceIsObserver_state_2) := by
  change @Eq (Except Failure Unit × State) _ _
  decide +kernel
def sourceIsObserver_command_2 : Command := CWE.TemporaryFileExecution.Command.read 5
def sourceIsObserver_command_3 : Command := CWE.TemporaryFileExecution.Command.open [10] 6 CWE.TemporaryFileExecution.OpenIntent.directoryList
def sourceIsObserver_command_4 : Command := CWE.TemporaryFileExecution.Command.list 6
theorem sourceIsObserver_commands : CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver.commands = [sourceIsObserver_command_0,sourceIsObserver_command_1,sourceIsObserver_command_2,sourceIsObserver_command_3,sourceIsObserver_command_4] := rfl
theorem sourceIsObserver_run : StateT.run (ExceptT.run (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver.commands)) sourceIsObserver_state_0 = ((.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute))), sourceIsObserver_state_2) := by
  rw [sourceIsObserver_commands]
  rw [program_using_cons_success _ _ _ _ _ sourceIsObserver_step_0]
  exact program_using_cons_failure _ _ _ _ _ _ sourceIsObserver_step_1
def sourceIsObserver_value : Result := .ran (finish sourceIsObserver_state_2 (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute))) (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute)))
theorem sourceIsObserver_evaluate : canonicalEvaluate .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver = sourceIsObserver_value := by
  exact canonical_evaluate_from_complete_execution .requireIntendedTemporaryAuthority CWE.TemporaryFileExecution.AdmissionExamples.sourceIsObserver sourceIsObserver_store sourceIsObserver_environment 1 (.error (CWE.TemporaryFileExecution.Failure.scoped
  (CWE.TemporaryPermissionsRuntime.Failure.denied 1 1 CWE.TemporaryPermissions.ModeAction.searchOrExecute))) sourceIsObserver_state_2 rfl rfl rfl (by
    rw [sourceIsObserver_initial]
    exact sourceIsObserver_run)

end CWE.TemporaryFileExecution.AdmissionStages
