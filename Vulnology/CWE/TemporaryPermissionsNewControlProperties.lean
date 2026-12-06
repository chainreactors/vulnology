import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.CWE.TemporaryPermissionsControlStability

/-! Exact node-level alignment between original prospective classification and
the real newly appended control. No resource validation, store, command or
permission evaluator is added. Unsupported schemes and membership failures keep
the original order and complete typed result. -/
namespace CWE.TemporaryPermissionsRuntime

/-- The Boolean guard is the original pre-creation guard. Its native Nat BEq
is bridged explicitly to the decide-equality BEq used by the shared lookup. -/
theorem fresh_control_is_the_original_unique_control
    (before after : Environment) (node : Nat) (control : NodeControl)
    (extension : ControlAppend before after node control)
    (freshControl : (before.controls.any fun entry => entry.1 == node) = false) :
    unique (.unknownControl node) (.ambiguousControl node) node after.controls = .ok control := by
  rw [extension.controls]
  unfold unique
  apply @CheckedInput.lookupUnique_fresh_singleton_append Failure Nat NodeControl
    ⟨fun left right => decide (left = right)⟩ inferInstance
  intro entry present
  change decide (entry.1 = node) = false
  rw [← Bool.beq_eq_decide_eq entry.1 node]
  exact Bool.eq_false_iff.mpr ((List.any_eq_false.mp freshControl) entry present)

end CWE.TemporaryPermissionsRuntime

namespace CWE.TemporaryPermissions

/-- The original mapped creation-mode success, including the mapping carried by
CreationPreparation.mode, proves scheme admission. No scheme is guessed. -/
theorem mapped_successful_creation_mode_requires_supported_scheme
    {Error : Type} (translate : ModeError → Error)
    (scheme : ControlScheme) (requested : Option RequestedMode)
    (apiDefault umask : Option Mode) (mode : CreationMode)
    (actual : (creationMode scheme requested apiDefault umask).mapError translate = .ok mode) :
    admitModeBits scheme = .ok () := by
  cases scheme with
  | modeBits => rfl
  | extended control =>
      rw [unsupported_controls_remain_explicit] at actual
      cases actual

end CWE.TemporaryPermissions

namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- This is an equality of the complete original Except outcomes. The actual
scheme check precedes original prospective classification on both sides; even
unsupported schemes remain explicit. Only the prepared packet's fields are
used, not its directory or any resource/store-validation premise. -/
theorem fresh_control_aligns_complete_prospective_permission
    (beforeEnvironment afterEnvironment : Environment) (node : Nat)
    (prepared : CreationContext)
    (extension : TemporaryPermissionsRuntime.ControlAppend beforeEnvironment afterEnvironment node
      ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩)
    (freshControl : (beforeEnvironment.controls.any fun entry => entry.1 == node) = false)
    (actor : Nat) (action : ModeAction) :
    (TemporaryPermissionsRuntime.nodePermission afterEnvironment actor node action).mapError Failure.scoped =
      ((TemporaryPermissionsRuntime.fromMode node (admitModeBits prepared.scheme)).mapError Failure.scoped >>=
        fun _ => (prospectiveClass beforeEnvironment actor prepared node).map fun principalClass =>
          (⟨actor, node, prepared.creator, principalClass, prepared.mode.effective, action,
            (prepared.mode.effective.forClass principalClass).permits action⟩ :
              TemporaryPermissionsRuntime.PermissionObservation)) := by
  have controlFound := TemporaryPermissionsRuntime.fresh_control_is_the_original_unique_control
    beforeEnvironment afterEnvironment node
    ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩
    extension freshControl
  cases schemeResult : admitModeBits prepared.scheme with
  | error reason =>
      simp only [TemporaryPermissionsRuntime.nodePermission, controlFound, CheckedInput.require,
        TemporaryPermissionsRuntime.fromMode, schemeResult, Except.mapError,
        bind, Except.bind, pure, Except.pure]
  | ok admittedUnit =>
      cases admittedUnit
      by_cases owner : actor = prepared.creator
      · simp only [TemporaryPermissionsRuntime.nodePermission, controlFound, CheckedInput.require,
          TemporaryPermissionsRuntime.fromMode, schemeResult, prospectiveClass, owner,
          if_true, Except.mapError, Except.map, bind, Except.bind, pure, Except.pure]
      · cases membership : TemporaryPermissionsRuntime.unique
          (.unknownMembership actor prepared.group) (.ambiguousMembership actor prepared.group)
          (actor, prepared.group) beforeEnvironment.memberships with
        | error reason =>
            simp only [TemporaryPermissionsRuntime.nodePermission, controlFound, CheckedInput.require,
              TemporaryPermissionsRuntime.fromMode, schemeResult, extension.memberships,
              prospectiveClass, owner, if_false, membership,
              Except.mapError, Except.map, bind, Except.bind, pure, Except.pure]
        | ok member =>
            cases member <;>
              simp only [TemporaryPermissionsRuntime.nodePermission, controlFound, CheckedInput.require,
                TemporaryPermissionsRuntime.fromMode, schemeResult, extension.memberships,
                prospectiveClass, owner, if_false, membership, classify,
                Except.mapError, Except.map, bind, Except.bind, pure, Except.pure]

/-- An admitted original creation scheme removes only that already successful
check. Missing and ambiguous memberships still remain complete typed failures;
the owner branch still performs no membership lookup. -/
theorem supported_scheme_aligns_complete_prospective_permission
    (beforeEnvironment afterEnvironment : Environment) (node : Nat)
    (prepared : CreationContext)
    (extension : TemporaryPermissionsRuntime.ControlAppend beforeEnvironment afterEnvironment node
      ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩)
    (freshControl : (beforeEnvironment.controls.any fun entry => entry.1 == node) = false)
    (supported : admitModeBits prepared.scheme = .ok ()) (actor : Nat) (action : ModeAction) :
    (TemporaryPermissionsRuntime.nodePermission afterEnvironment actor node action).mapError Failure.scoped =
      (prospectiveClass beforeEnvironment actor prepared node).map fun principalClass =>
        (⟨actor, node, prepared.creator, principalClass, prepared.mode.effective, action,
          (prepared.mode.effective.forClass principalClass).permits action⟩ :
            TemporaryPermissionsRuntime.PermissionObservation) := by
  rw [fresh_control_aligns_complete_prospective_permission beforeEnvironment afterEnvironment
    node prepared extension freshControl actor action]
  simp only [supported, TemporaryPermissionsRuntime.fromMode, Except.mapError,
    bind, Except.bind, pure, Except.pure]

end CWE.TemporaryFileExecution
