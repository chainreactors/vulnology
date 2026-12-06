/-! Fixed source admission over existing parent permissions and prospective new
mode bits. No future file Resource/artifact exists here. Only .planned records
are added; original lower operations remain the sole actual effect producers. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private def prospectiveClass (environment : Environment) (actor : Nat)
    (prepared : CreationContext) (node : Nat) : Except Failure PrincipalClass := do
  if actor = prepared.creator then pure .owner else do
    let membership ← (TemporaryPermissionsRuntime.unique
      (.unknownMembership actor prepared.group) (.ambiguousMembership actor prepared.group)
      (actor, prepared.group) environment.memberships).mapError Failure.scoped
    (TemporaryPermissionsRuntime.fromMode node
      (classify actor prepared.creator (some membership))).mapError Failure.scoped

private def futureFileIntent (environment : Environment) (actor node : Nat)
    (action : ModeAction) : Except TemporaryPermissionsRuntime.Failure Bool :=
  TemporaryPermissionsRuntime.unique (.unknownFileIntent actor node action)
    (.ambiguousFileIntent actor node action) (actor, node, action) environment.fileIntent

private def futureExposureIntent (environment : Environment) (actor node : Nat)
    (exposure : TemporaryFileExposure ModeAction) : Except TemporaryPermissionsRuntime.Failure Bool :=
  TemporaryPermissionsRuntime.unique (.unknownExposureIntent actor node exposure)
    (.ambiguousExposureIntent actor node exposure) (actor, node, exposure) environment.exposureIntent

private def plannedFileGrant (input : Creation) (prepared : CreationContext)
    (observer : Nat) (principalClass : PrincipalClass) (action : ModeAction) : Action Unit := do
  if (prepared.mode.effective.forClass principalClass).permits action then
    let state ← get
    let intended ← checkedScope (futureFileIntent state.environment observer input.id action)
    let _ ← emit (.planned (.fileGrant observer input.id principalClass prepared.mode.effective action intended))
    if !intended then throw (.admission (.unintendedFileGrant observer input.id action))

private def plannedExposure (input : Creation) (prepared : CreationContext)
    (actor : Nat) (exposure : TemporaryFileExposure ModeAction) : Action Unit := do
  let state ← get
  let intended ← checkedScope (futureExposureIntent state.environment actor input.id exposure)
  let _ ← emit (.planned (.exposure actor input.id prepared.directory.node.id exposure intended))
  if !intended then
    throw (.admission (.unintendedExposure actor input.id prepared.directory.node.id exposure))

private def retainPlannedBlock (actor : Nat) (probe : Probe)
    (reason : TemporaryPermissionsRuntime.Failure) : Action Unit := do
  let _ ← emit (.planned (.parentBlocked actor probe reason))
  pure ()

/-- Target-parent read and search are separate. Only the exact original denied
is a known blocked plan; every unknown/ambiguous/unsupported error propagates. -/
private def parentBit (actor : Nat) (directory : Resource) (probe : Probe)
    (action : ModeAction) : Action Bool := do
  let state ← get
  let permission ← checkedScope
    (TemporaryPermissionsRuntime.configuredPermission state.environment actor directory action)
  match TemporaryPermissionsRuntime.requireGrant permission with
  | .error (.denied subject node operation) =>
      retainPlannedBlock actor probe (.denied subject node operation)
      pure false
  | .error reason => throw (.scoped reason)
  | .ok () => pure true

private def planSubject (input : Creation) (prepared : CreationContext) (actor : Nat) : Action Unit := do
  let state ← get
  match TemporaryPermissionsRuntime.searchAncestors state.environment actor prepared.directory with
  | .error (.denied subject node action) =>
      retainPlannedBlock actor .parentDiscovery (.denied subject node action)
      retainPlannedBlock actor .fileRead (.denied subject node action)
  | .error reason => throw (.scoped reason)
  | .ok _ =>
      let names ← parentBit actor prepared.directory .parentDiscovery .read
      (if names then plannedExposure input prepared actor .existence else pure ()) >>= fun _ => do
        let search ← parentBit actor prepared.directory .fileRead .searchOrExecute
        if search then
          let principalClass ← liftExcept (prospectiveClass state.environment actor prepared input.id)
          if (prepared.mode.effective.forClass principalClass).permits .read then
            plannedExposure input prepared actor (.access .read)

/-- The observer supplies configured-grant evidence. Observer and source actor
are the two explicit subjects of possible probe/source read/list effects. -/
def admitCreation (input : Creation) (prepared : CreationContext) : Action Unit := do
  let state ← get
  let observer ← liftExcept (CheckedInput.require Failure.unknownObserver state.observer)
  let principalClass ← liftExcept (prospectiveClass state.environment observer prepared input.id)
  let _ ← [ModeAction.read, ModeAction.write].forM fun action =>
    plannedFileGrant input prepared observer principalClass action
  ([observer, state.actor].eraseDups).forM fun actor => planSubject input prepared actor

def admittedCreate (input : Creation) : Action Unit :=
  createWithAdmission admitCreation input

inductive EvaluationMode where
  | observe
  | requireIntendedTemporaryAuthority
  deriving DecidableEq

private def admittedCommand : Command → Action Unit
  | .create input => admittedCreate input
  | .open path number intent => command (.open path number intent)
  | .read number => command (.read number)
  | .list number => command (.list number)

/-- A closed canonical assembly. Generic evaluateUsing handlers are not seals. -/
def canonicalEvaluate : EvaluationMode → Request → Result
  | .observe => evaluate
  | .requireIntendedTemporaryAuthority => evaluateUsing admittedCommand

structure CanonicalActualRun (mode : EvaluationMode) where
  request : Request
  result : Result
  actual : canonicalEvaluate mode request = result

abbrev SafeActualRun := CanonicalActualRun .requireIntendedTemporaryAuthority

def CanonicalActualRun.ofRequest (mode : EvaluationMode) (request : Request) :
    CanonicalActualRun mode := ⟨request, canonicalEvaluate mode request, rfl⟩

theorem canonical_observe_is_the_existing_fixed_evaluator (request : Request) :
    canonicalEvaluate .observe request = evaluate request := by
  rfl

theorem safe_run_seal_has_only_the_fixed_canonical_evaluator (run : SafeActualRun) :
    canonicalEvaluate .requireIntendedTemporaryAuthority run.request = run.result := by
  exact run.actual

end CWE.TemporaryFileExecution
