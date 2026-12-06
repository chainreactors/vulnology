import Vulnology.CWE.TemporaryPermissionsAncestorStability

/-! Complete observations of a previously validated resource survive a
finite sequence of real fresh appends. Each step retains its own singleton
store/control witness; historical snapshots are not equated. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

/-- One supplied resource is transported across exactly one fresh store append
and its matching control append. This is a proof relation, not an evaluator. -/
def FreshResourceStep (before after : Environment × Resource) : Prop :=
  ∃ resourceExtension : FreshResourceAppend before.2 after.2,
    ∃ control : NodeControl,
      ControlAppend before.1 after.1 resourceExtension.store.node.id control

/-- The original successful validation and complete observable outcomes are
retained. Full typed errors, false grants and false intentions remain distinct.
Ancestor content is compared in order without equating historical resources. -/
structure ResourceObservationStability (before after : Environment × Resource)
    (resolved : FileInformationRuntime.Resolved) : Prop where
  validated : validateResource after.1 after.2 = .ok resolved
  configured : ∀ (actor : Nat) (action : ModeAction),
    configuredPermission after.1 actor after.2 action =
      configuredPermission before.1 actor before.2 action
  required : ∀ (actor : Nat) (action : ModeAction),
    (configuredPermission after.1 actor after.2 action >>= requireGrant) =
      (configuredPermission before.1 actor before.2 action >>= requireGrant)
  fileIntent : ∀ (actor : Nat) (action : ModeAction),
    intendedFileAction after.1 actor after.2 action =
      intendedFileAction before.1 actor before.2 action
  exposureIntent : ∀ (actor : Nat) (exposure : TemporaryFileExposure ModeAction),
    intendedExposure after.1 actor after.2 exposure =
      intendedExposure before.1 actor before.2 exposure
  ancestorContent : ∀ actor : Nat,
    (searchAncestors after.1 actor after.2).map (List.map AncestorObservation.content) =
      (searchAncestors before.1 actor before.2).map (List.map AncestorObservation.content)

/-- The zero-append case retains the same resource and environment. -/
theorem ResourceObservationStability.refl (original : Environment × Resource)
    (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource original.1 original.2 = .ok resolved) :
    ResourceObservationStability original original resolved := by
  exact ⟨actual, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩

/-- Compose exact observations, retaining the validation needed by the next
real append. This composition makes no singleton claim about the full history. -/
theorem ResourceObservationStability.trans
    {before middle after : Environment × Resource}
    {resolved : FileInformationRuntime.Resolved}
    (first : ResourceObservationStability before middle resolved)
    (second : ResourceObservationStability middle after resolved) :
    ResourceObservationStability before after resolved := by
  exact ⟨second.validated,
    fun actor action => (second.configured actor action).trans (first.configured actor action),
    fun actor action => (second.required actor action).trans (first.required actor action),
    fun actor action => (second.fileIntent actor action).trans (first.fileIntent actor action),
    fun actor exposure => (second.exposureIntent actor exposure).trans (first.exposureIntent actor exposure),
    fun actor => (second.ancestorContent actor).trans (first.ancestorContent actor)⟩

/-- Reuse every original one-step law; no permission, intent or ancestor
computation is reimplemented in this module. -/
theorem fresh_resource_step_preserves_complete_observations
    (before after : Environment × Resource) (step : FreshResourceStep before after)
    (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource before.1 before.2 = .ok resolved) :
    ResourceObservationStability before after resolved := by
  rcases step with ⟨resourceExtension, control, environmentExtension⟩
  exact ⟨fresh_append_preserves_complete_resource_validation before.1 after.1 before.2 after.2
      resourceExtension control environmentExtension resolved actual,
    fun actor action => fresh_append_preserves_complete_configured_permission
      before.1 after.1 before.2 after.2 resourceExtension control environmentExtension
      actor action resolved actual,
    fun actor action => fresh_append_preserves_complete_required_permission
      before.1 after.1 before.2 after.2 resourceExtension control environmentExtension
      actor action resolved actual,
    fun actor action => fresh_append_preserves_complete_file_intent
      before.1 after.1 before.2 after.2 resourceExtension control environmentExtension
      actor action resolved actual,
    fun actor exposure => fresh_append_preserves_complete_exposure_intent
      before.1 after.1 before.2 after.2 resourceExtension control environmentExtension
      actor exposure resolved actual,
    fun actor => fresh_append_preserves_complete_ancestor_content
      before.1 after.1 before.2 after.2 resourceExtension control environmentExtension
      actor resolved actual⟩

/-- The core transitive closure records one or more actual singleton appends.
The original resolved target unlocks each next step in order. Zero appends are
covered separately by ResourceObservationStability.refl. -/
theorem fresh_resource_steps_preserve_complete_observations
    (before after : Environment × Resource)
    (steps : Relation.TransGen FreshResourceStep before after)
    (resolved : FileInformationRuntime.Resolved) :
    validateResource before.1 before.2 = .ok resolved →
      ResourceObservationStability before after resolved := by
  induction steps with
  | single step =>
      intro actual
      exact fresh_resource_step_preserves_complete_observations _ _ step resolved actual
  | tail previous step retained =>
      intro actual
      have first := retained actual
      exact first.trans
        (fresh_resource_step_preserves_complete_observations _ _ step resolved first.validated)

end CWE.TemporaryPermissionsRuntime
