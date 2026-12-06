import Vulnology.CWE.TemporaryPermissionsInterpretation
import Vulnology.CWE.FileStoreResolutionStability

/-! Complete original permission/intent outcomes for a locally validated old
resource survive fresh store/control append. Unknown, ambiguous, unsupported
and denied results are preserved as typed errors; no grant default is used. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

/-- These are the exact static fields retained by the original creation
commit. The single added control does not replace an earlier row. -/
structure ControlAppend (before after : Environment) (node : Nat) (control : NodeControl) : Prop where
  routes : after.routes = before.routes
  controls : after.controls = before.controls ++ [(node, control)]
  memberships : after.memberships = before.memberships
  fileIntent : after.fileIntent = before.fileIntent
  exposureIntent : after.exposureIntent = before.exposureIntent

/-- Only actual node/path identity is compared across the two supplied
resources. Their original snapshots and versions are never equated. -/
structure FreshResourceAppend (before after : Resource) where
  store : FileInformationRuntime.FreshNodeAppend before.snapshot after.snapshot
  path : after.path = before.path
  node : after.node = before.node

/-- An irrelevant new control preserves the original complete node-level
observation, including its first metadata error. This proof rule does not
expose or replace the original private permission evaluator. -/
theorem fresh_control_preserves_original_node_permission
    (before after : Environment) (newNode : Nat) (control : NodeControl)
    (extension : ControlAppend before after newNode control)
    (actor node : Nat) (action : ModeAction) (different : node ≠ newNode) :
    nodePermission after actor node action = nodePermission before actor node action := by
  have sameControl : unique (.unknownControl node) (.ambiguousControl node) node after.controls =
      unique (.unknownControl node) (.ambiguousControl node) node before.controls := by
    rw [extension.controls]
    unfold unique
    apply @CheckedInput.lookupUnique_append_singleton_irrelevant Failure Nat NodeControl
      ⟨fun left right => decide (left = right)⟩
    simpa using different.symm
  unfold nodePermission
  rw [sameControl, extension.memberships]

/-- Keep the original returned resolution and the exact original Boolean
guard. No LawfulBEq Node assumption is needed to reinterpret that guard. -/
theorem validated_resource_retains_original_resolution_and_guard
    (environment : Environment) (resource : Resource) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource environment resource = .ok resolved) :
    FileInformationRuntime.resolveWithRoutes environment.routes resource.snapshot resource.path = .ok resolved ∧
      (resolved.canonical != resource.path || resolved.node != resource.node) = false := by
  cases original : FileInformationRuntime.resolveWithRoutes environment.routes resource.snapshot resource.path with
  | error reason =>
      simp [validateResource, original, fromFile, Except.mapError,
        bind, Except.bind, pure, Except.pure] at actual
  | ok obtained =>
      cases accepted : obtained.canonical != resource.path || obtained.node != resource.node with
      | true =>
          simp [validateResource, original, fromFile, Except.mapError, accepted,
            bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at actual
      | false =>
          simp only [validateResource, original, fromFile, Except.mapError, accepted,
            Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure] at actual
          cases actual
          exact ⟨rfl, accepted⟩

/-- Canonical path equality follows from the original guard over lawful Nat
lists. This makes no equality claim about the separately supplied Node. -/
theorem validated_resource_retains_original_canonical_path
    (environment : Environment) (resource : Resource) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource environment resource = .ok resolved) :
    resolved.canonical = resource.path := by
  have accepted := (validated_resource_retains_original_resolution_and_guard
    environment resource resolved actual).2
  exact bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp accepted).1

theorem fresh_append_preserves_complete_resource_validation
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    validateResource afterEnvironment after = .ok resolved := by
  obtain ⟨original, accepted⟩ :=
    validated_resource_retains_original_resolution_and_guard beforeEnvironment before resolved actual
  have current : FileInformationRuntime.resolveWithRoutes afterEnvironment.routes after.snapshot before.path =
      .ok resolved := by
    rw [environmentExtension.routes]
    exact FileInformationRuntime.fresh_append_preserves_complete_successful_resolution
      beforeEnvironment.routes before.snapshot after.snapshot resourceExtension.store before.path resolved original
  simp only [validateResource, current, fromFile, Except.mapError,
    resourceExtension.path, resourceExtension.node, accepted,
    Bool.false_eq_true, if_false, bind, Except.bind, pure, Except.pure]

/-- This equality preserves the entire Except result, including unknown,
ambiguous or unsupported metadata and a successful observation whose grant
is false. It is parameterized by one supplied subject; no all-actors admission
premise is introduced. -/
theorem fresh_append_preserves_complete_configured_permission
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (actor : Nat) (action : ModeAction) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    configuredPermission afterEnvironment actor after action =
      configuredPermission beforeEnvironment actor before action := by
  have current := fresh_append_preserves_complete_resource_validation beforeEnvironment afterEnvironment
    before after resourceExtension control environmentExtension resolved actual
  have original := (validated_resource_retains_original_resolution_and_guard
    beforeEnvironment before resolved actual).1
  have checked := FileInformationRuntime.successful_resolution_retains_checked_target
    beforeEnvironment.routes before.snapshot before.path resolved original
  have stored := (FileInformationRuntime.nodeById_success_identifies_original_row
    before.snapshot resolved.node.id resolved.node checked).1
  have different := resourceExtension.store.freshId resolved.node stored
  simp only [configuredPermission, actual, current, bind, Except.bind, pure, Except.pure]
  exact fresh_control_preserves_original_node_permission beforeEnvironment afterEnvironment
    resourceExtension.store.node.id control environmentExtension actor resolved.node.id action different

/-- Requiring the unchanged observation also preserves the exact denial and
all earlier errors. No false grant is converted into a successful action. -/
theorem fresh_append_preserves_complete_required_permission
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (actor : Nat) (action : ModeAction) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    (configuredPermission afterEnvironment actor after action >>= requireGrant) =
      (configuredPermission beforeEnvironment actor before action >>= requireGrant) := by
  rw [fresh_append_preserves_complete_configured_permission beforeEnvironment afterEnvironment
    before after resourceExtension control environmentExtension actor action resolved actual]

theorem fresh_append_preserves_complete_file_intent
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (actor : Nat) (action : ModeAction) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    intendedFileAction afterEnvironment actor after action =
      intendedFileAction beforeEnvironment actor before action := by
  have current := fresh_append_preserves_complete_resource_validation beforeEnvironment afterEnvironment
    before after resourceExtension control environmentExtension resolved actual
  simp only [intendedFileAction, actual, current, bind, Except.bind, pure, Except.pure]
  rw [environmentExtension.fileIntent]

theorem fresh_append_preserves_complete_exposure_intent
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (actor : Nat) (exposure : TemporaryFileExposure ModeAction) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    intendedExposure afterEnvironment actor after exposure =
      intendedExposure beforeEnvironment actor before exposure := by
  have current := fresh_append_preserves_complete_resource_validation beforeEnvironment afterEnvironment
    before after resourceExtension control environmentExtension resolved actual
  simp only [intendedExposure, actual, current, bind, Except.bind, pure, Except.pure]
  rw [environmentExtension.exposureIntent]

end CWE.TemporaryPermissionsRuntime
