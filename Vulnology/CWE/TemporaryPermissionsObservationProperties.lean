import Vulnology.CWE.TemporaryPermissionsInterpretation

/-! Successful observations retain their original lower execution provenance.
These contracts inspect the existing Except computations; they add no evaluator,
permission default, replacement resource or independently fabricated artifact. -/
namespace ExceptResult

private theorem bind_success {Error Input Output : Type}
    (value : Except Error Input) (next : Input → Except Error Output) (output : Output) :
    (value >>= next) = .ok output ↔
      ∃ input, value = .ok input ∧ next input = .ok output := by
  cases value <;> simp [bind, Except.bind]

private theorem mapError_success {Error OtherError Value : Type}
    (convert : Error → OtherError) (result : Except Error Value) (value : Value) :
    result.mapError convert = .ok value ↔ result = .ok value := by
  cases result <;> simp [Except.mapError]

end ExceptResult

namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

/-- A successful original configured permission binds the actor and action
actually requested. No claim about the native Node Boolean equality is needed. -/
private theorem successful_node_permission_retains_requested_fields
    (environment : Environment) (actor node : Nat) (action : ModeAction)
    (permission : PermissionObservation)
    (actual : nodePermission environment actor node action = .ok permission) :
    permission.actor = actor ∧ permission.node = node ∧ permission.action = action := by
  unfold nodePermission at actual
  obtain ⟨control, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  obtain ⟨scheme, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  obtain ⟨checked, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  obtain ⟨mode, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  obtain ⟨owner, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  by_cases owns : actor = owner
  · have returned : (⟨actor, node, owner, .owner, mode, action,
        (mode.forClass .owner).permits action⟩ : PermissionObservation) = permission := by
      simpa only [owns, if_pos, pure, Except.pure, bind, Except.bind, Except.ok.injEq] using actual
    cases returned
    exact ⟨rfl, rfl, rfl⟩
  · simp only [owns, if_neg] at actual
    obtain ⟨group, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
    obtain ⟨membership, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
    obtain ⟨principalClass, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
    have returned : (⟨actor, node, owner, principalClass, mode, action,
        (mode.forClass principalClass).permits action⟩ : PermissionObservation) = permission :=
      Except.ok.inj actual
    cases returned
    exact ⟨rfl, rfl, rfl⟩

theorem successful_configured_permission_retains_requested_actor_and_action
    (environment : Environment) (actor : Nat) (resource : Resource) (action : ModeAction)
    (permission : PermissionObservation)
    (actual : configuredPermission environment actor resource action = .ok permission) :
    permission.actor = actor ∧ permission.action = action := by
  unfold configuredPermission at actual
  obtain ⟨resolved, _, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  have fields := successful_node_permission_retains_requested_fields
    environment actor resolved.node.id action permission actual
  exact ⟨fields.1, fields.2.2⟩

/-- Every field is bound to the actual original lower computation and its exact
operation policy. The resource is the caller's versioned resource, rather than
an unvalidated replacement manufactured from an observation. -/
def ReadObservationOrigin (environment : Environment) (actor : Nat) (resource : Resource)
    (observation : ReadObservation) : Prop :=
  observation.resource = resource ∧
  ∃ actual,
    validateResource environment resource = .ok actual ∧
    (∃ values, actual.node.body = .data values) ∧
    searchAncestors environment actor resource = .ok observation.ancestors ∧
    configuredPermission environment actor resource .read = .ok observation.permission ∧
    requireGrant observation.permission = .ok () ∧
    FileInformationRuntime.rawRead
      (operationPolicy environment
        [((actor, actual.canonical, .open), observation.permission.granted),
         ((actor, actual.canonical, .read), observation.permission.granted)])
      actor resource.snapshot actual = .ok observation.artifact

/-- Keep the original Boolean body guard verbatim. This contract does not infer
propositional Body or Node equality from a user-defined BEq operation. -/
def ListingObservationOrigin (environment : Environment) (actor : Nat) (directory : Resource)
    (observation : ListingObservation) : Prop :=
  observation.directory = directory ∧
  ∃ actual,
    validateResource environment directory = .ok actual ∧
    (actual.node.body != .directory) = false ∧
    searchAncestors environment actor directory = .ok observation.ancestors ∧
    configuredPermission environment actor directory .read = .ok observation.permission ∧
    requireGrant observation.permission = .ok () ∧
    FileInformationRuntime.rawList
      (operationPolicy environment
        [((actor, actual.canonical, .open), observation.permission.granted),
         ((actor, actual.canonical, .list), observation.permission.granted)])
      actor directory.snapshot actual = .ok observation.artifact

theorem successful_read_retains_original_lower_provenance
    (environment : Environment) (actor : Nat) (resource : Resource)
    (observation : ReadObservation)
    (actual : readFile environment actor resource = .ok observation) :
    ReadObservationOrigin environment actor resource observation := by
  unfold readFile at actual
  obtain ⟨resolved, validated, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  cases body : resolved.node.body with
  | directory =>
      simp [body, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at actual
  | source tokens =>
      simp [body, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at actual
  | data values =>
      simp only [body, pure, Except.pure, bind, Except.bind] at actual
      obtain ⟨ancestors, searched, actual⟩ :=
        (ExceptResult.bind_success (searchAncestors environment actor resource) _ _).mp actual
      obtain ⟨permission, configured, actual⟩ :=
        (ExceptResult.bind_success (configuredPermission environment actor resource .read) _ _).mp actual
      obtain ⟨grantUnit, granted, actual⟩ :=
        (ExceptResult.bind_success (requireGrant permission) _ _).mp actual
      cases grantUnit
      let policy := operationPolicy environment
        [((actor, resolved.canonical, .open), permission.granted),
         ((actor, resolved.canonical, .read), permission.granted)]
      obtain ⟨artifact, obtained, actual⟩ := (ExceptResult.bind_success
        (fromFile (FileInformationRuntime.rawRead policy actor resource.snapshot resolved)) _ _).mp actual
      have obtainedRaw : FileInformationRuntime.rawRead policy
          actor resource.snapshot resolved = .ok artifact := by
        apply (ExceptResult.mapError_success Failure.file _ _).mp
        simpa only [fromFile] using obtained
      have returned : (⟨resource, ancestors, permission, artifact⟩ : ReadObservation) = observation := by
        simpa only [pure, Except.pure, Except.ok.injEq] using actual
      cases returned
      exact ⟨rfl, resolved, validated, ⟨values, body⟩, searched, configured, granted, obtainedRaw⟩

theorem successful_listing_retains_original_lower_provenance
    (environment : Environment) (actor : Nat) (directory : Resource)
    (observation : ListingObservation)
    (actual : listDirectory environment actor directory = .ok observation) :
    ListingObservationOrigin environment actor directory observation := by
  unfold listDirectory at actual
  obtain ⟨resolved, validated, actual⟩ := (ExceptResult.bind_success _ _ _).mp actual
  cases guard : resolved.node.body != .directory with
  | true =>
      simp [guard, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at actual
  | false =>
      simp only [guard, Bool.false_eq_true, if_false, pure, Except.pure, bind, Except.bind] at actual
      obtain ⟨ancestors, searched, actual⟩ :=
        (ExceptResult.bind_success (searchAncestors environment actor directory) _ _).mp actual
      obtain ⟨permission, configured, actual⟩ :=
        (ExceptResult.bind_success (configuredPermission environment actor directory .read) _ _).mp actual
      obtain ⟨grantUnit, granted, actual⟩ :=
        (ExceptResult.bind_success (requireGrant permission) _ _).mp actual
      cases grantUnit
      let policy := operationPolicy environment
        [((actor, resolved.canonical, .open), permission.granted),
         ((actor, resolved.canonical, .list), permission.granted)]
      obtain ⟨artifact, obtained, actual⟩ := (ExceptResult.bind_success
        (fromFile (FileInformationRuntime.rawList policy actor directory.snapshot resolved)) _ _).mp actual
      have obtainedRaw : FileInformationRuntime.rawList policy
          actor directory.snapshot resolved = .ok artifact := by
        apply (ExceptResult.mapError_success Failure.file _ _).mp
        simpa only [fromFile] using obtained
      have returned : (⟨directory, ancestors, permission, artifact⟩ : ListingObservation) = observation := by
        simpa only [pure, Except.pure, Except.ok.injEq] using actual
      cases returned
      exact ⟨rfl, resolved, validated, guard, searched, configured, granted, obtainedRaw⟩

end CWE.TemporaryPermissionsRuntime
