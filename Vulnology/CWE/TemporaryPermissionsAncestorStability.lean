import Vulnology.Theories.ExceptFoldProperties
import Vulnology.CWE.TemporaryPermissionsControlStability

/-! Fresh append stability for the original ancestor search. Complete ordered
path/node/permission content and exact first errors are compared separately
from the original snapshot/version provenance. No prefix routes, fabricated
resources, second walker or permission defaults are introduced. -/
namespace CWE.TemporaryPermissionsRuntime

open TemporaryPermissions

/-- The original observation fields independent of its historical snapshot
and version. The latter fields are covered by the provenance theorem below. -/
def AncestorObservation.content (observation : AncestorObservation) :
    FileInformationRuntime.Path × FileInformationRuntime.Node × PermissionObservation :=
  (observation.resource.path, observation.resource.node, observation.permission)

theorem successful_ancestor_observations_retain_target_provenance
    (environment : Environment) (actor : Nat) (target : Resource)
    (observations : List AncestorObservation)
    (actual : searchAncestors environment actor target = .ok observations) :
    ∀ observation ∈ observations,
      observation.resource.snapshot = target.snapshot ∧ observation.resource.version = target.version := by
  let invariant := fun values : List AncestorObservation =>
    ∀ observation ∈ values,
      observation.resource.snapshot = target.snapshot ∧ observation.resource.version = target.version
  cases validated : validateResource environment target with
  | error reason => simp [searchAncestors, validated, bind, Except.bind] at actual
  | ok resolved =>
      cases rootFound : fromFile (FileInformationRuntime.nodeById target.snapshot 0) with
      | error reason => simp [searchAncestors, validated, rootFound, bind, Except.bind] at actual
      | ok root =>
          let originalStep : List AncestorObservation → Nat → Except Failure (List AncestorObservation) :=
            fun values length => do
              let ancestorPath := target.path.take length
              let node ← fromFile (FileInformationRuntime.walk target.snapshot root ancestorPath)
              if node.body != .directory then throw (.file .notDirectory)
              let permission ← nodePermission environment actor node.id .searchOrExecute
              requireGrant permission
              let resource : Resource := ⟨target.version, target.snapshot, ancestorPath, node⟩
              pure (values ++ [⟨resource, permission⟩])
          have folded : (List.range target.path.length).foldlM originalStep [] = .ok observations := by
            simpa only [searchAncestors, originalStep, validated, rootFound,
              bind, Except.bind, pure, Except.pure] using actual
          apply ExceptResult.foldlM_success_preserves invariant originalStep _
            (List.range target.path.length) [] (by simp [invariant]) observations folded
          intro before length retained after obtained
          cases walked : fromFile (FileInformationRuntime.walk target.snapshot root (target.path.take length)) with
          | error reason => simp [originalStep, walked, bind, Except.bind] at obtained
          | ok node =>
              cases directory : node.body != .directory with
              | true =>
                  simp [originalStep, walked, directory, bind, Except.bind,
                    throw, throwThe, MonadExceptOf.throw] at obtained
              | false =>
                  cases permissionFound : nodePermission environment actor node.id .searchOrExecute with
                  | error reason =>
                      simp [originalStep, walked, directory, permissionFound,
                        bind, Except.bind, pure, Except.pure] at obtained
                  | ok permission =>
                      cases granted : requireGrant permission with
                      | error reason =>
                          simp [originalStep, walked, directory, permissionFound, granted,
                            bind, Except.bind, pure, Except.pure] at obtained
                      | ok grantedUnit =>
                          cases grantedUnit
                          simp only [originalStep, walked, directory, Bool.false_eq_true, if_false,
                            permissionFound, granted, bind, Except.bind, pure, Except.pure,
                            Except.ok.injEq] at obtained
                          subst after
                          intro observation present
                          rcases List.mem_append.mp present with earlier | latest
                          · exact retained observation earlier
                          · have same := List.mem_singleton.mp latest
                            subst observation
                            exact ⟨rfl, rfl⟩

/-- Compare the complete original ordered content and first failure. The
supplied target has actually passed the original validator; no global store
well-formedness or route entry for an ancestor prefix is assumed. -/
theorem fresh_append_preserves_complete_ancestor_content
    (beforeEnvironment afterEnvironment : Environment) (before after : Resource)
    (resourceExtension : FreshResourceAppend before after) (control : NodeControl)
    (environmentExtension : ControlAppend beforeEnvironment afterEnvironment resourceExtension.store.node.id control)
    (actor : Nat) (resolved : FileInformationRuntime.Resolved)
    (actual : validateResource beforeEnvironment before = .ok resolved) :
    (searchAncestors afterEnvironment actor after).map (List.map AncestorObservation.content) =
      (searchAncestors beforeEnvironment actor before).map (List.map AncestorObservation.content) := by
  have current := fresh_append_preserves_complete_resource_validation beforeEnvironment afterEnvironment
    before after resourceExtension control environmentExtension resolved actual
  have original := (validated_resource_retains_original_resolution_and_guard
    beforeEnvironment before resolved actual).1
  have canonical := validated_resource_retains_original_canonical_path beforeEnvironment before resolved actual
  obtain ⟨root, rootFound, _, resolvedWalk⟩ :=
    FileInformationRuntime.successful_resolution_retains_checked_root_and_walk
      beforeEnvironment.routes before.snapshot before.path resolved original
  have checkedRoot : FileInformationRuntime.nodeById before.snapshot root.id = .ok root := by
    rw [(FileInformationRuntime.nodeById_success_identifies_original_row before.snapshot 0 root rootFound).2]
    exact rootFound
  have targetWalk : FileInformationRuntime.walk before.snapshot root before.path = .ok resolved.node := by
    simpa only [canonical] using resolvedWalk
  have currentRoot := FileInformationRuntime.fresh_append_preserves_successful_node_lookup
    before.snapshot after.snapshot resourceExtension.store 0 root rootFound
  have prefixes := FileInformationRuntime.fresh_append_preserves_every_used_prefix
    before.snapshot after.snapshot resourceExtension.store root resolved.node before.path checkedRoot targetWalk
  let originalStep : List AncestorObservation → Nat → Except Failure (List AncestorObservation) :=
    fun values length => do
      let ancestorPath := before.path.take length
      let node ← fromFile (FileInformationRuntime.walk before.snapshot root ancestorPath)
      if node.body != .directory then throw (.file .notDirectory)
      let permission ← nodePermission beforeEnvironment actor node.id .searchOrExecute
      requireGrant permission
      let resource : Resource := ⟨before.version, before.snapshot, ancestorPath, node⟩
      pure (values ++ [⟨resource, permission⟩])
  let currentStep : List AncestorObservation → Nat → Except Failure (List AncestorObservation) :=
    fun values length => do
      let ancestorPath := after.path.take length
      let node ← fromFile (FileInformationRuntime.walk after.snapshot root ancestorPath)
      if node.body != .directory then throw (.file .notDirectory)
      let permission ← nodePermission afterEnvironment actor node.id .searchOrExecute
      requireGrant permission
      let resource : Resource := ⟨after.version, after.snapshot, ancestorPath, node⟩
      pure (values ++ [⟨resource, permission⟩])
  have each : ∀ (left right : List AncestorObservation) (length : Nat),
      right.map AncestorObservation.content = left.map AncestorObservation.content →
      (currentStep right length).map (List.map AncestorObservation.content) =
        (originalStep left length).map (List.map AncestorObservation.content) := by
    intro left right length same
    obtain ⟨node, originalPrefix, currentPrefix, checked, _⟩ := prefixes length
    have stored := (FileInformationRuntime.nodeById_success_identifies_original_row
      before.snapshot node.id node checked).1
    have different := resourceExtension.store.freshId node stored
    have permissionSame := fresh_control_preserves_original_node_permission
      beforeEnvironment afterEnvironment resourceExtension.store.node.id control environmentExtension
      actor node.id .searchOrExecute different
    cases directory : node.body != .directory with
    | true =>
        simp [originalStep, currentStep, resourceExtension.path, originalPrefix, currentPrefix,
          fromFile, Except.mapError, directory, bind, Except.bind, Except.map,
          throw, throwThe, MonadExceptOf.throw]
    | false =>
        cases permissionFound : nodePermission beforeEnvironment actor node.id .searchOrExecute with
        | error reason =>
            simp [originalStep, currentStep, resourceExtension.path, originalPrefix, currentPrefix,
              fromFile, Except.mapError, directory, permissionSame, permissionFound,
              bind, Except.bind, pure, Except.pure, Except.map]
        | ok permission =>
            cases granted : requireGrant permission with
            | error reason =>
                simp [originalStep, currentStep, resourceExtension.path, originalPrefix, currentPrefix,
                  fromFile, Except.mapError, directory, permissionSame, permissionFound, granted,
                  bind, Except.bind, pure, Except.pure, Except.map]
            | ok grantedUnit =>
                cases grantedUnit
                simp [originalStep, currentStep, resourceExtension.path, originalPrefix, currentPrefix,
                  fromFile, Except.mapError, directory, permissionSame, permissionFound, granted,
                  bind, Except.bind, pure, Except.pure, Except.map,
                  List.map_append, AncestorObservation.content, same]
  have folded := ExceptResult.foldlM_preserves_projection originalStep currentStep
    (List.map AncestorObservation.content) (List.map AncestorObservation.content) each
    (List.range before.path.length) [] [] rfl
  simpa only [searchAncestors, originalStep, currentStep, actual, current, rootFound, currentRoot,
    fromFile, Except.mapError, bind, Except.bind, pure, Except.pure, resourceExtension.path] using folded

end CWE.TemporaryPermissionsRuntime
