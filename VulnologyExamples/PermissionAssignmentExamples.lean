import Vulnology.CWE.PermissionModel
import Vulnology.CWE.PermissionPolicy

namespace CWE.PermissionExamples

open PermissionProtocol

inductive Operation where
  | create
  | copy
  | assign
  deriving DecidableEq

structure Request where
  phase : PermissionPhase
  operation : Operation
  source : Nat
  target : Nat
  sourcePolicy : Policy
  desired : Policy
  productTemplate : Bool
  aware : Bool
  involved : Bool
  deriving DecidableEq

def inherited (request : Request) : Option PermissionProtocol.State := some ⟨request.sourcePolicy, some request.source⟩

def repaired (request : Request) : Option PermissionProtocol.State := some ⟨securePolicy request.desired.owner, none⟩

def userAssigned (request : Request) : Option PermissionProtocol.State := some ⟨request.desired, none⟩

def worldWritable (request : Request) : Option PermissionProtocol.State :=
  some ⟨{ securePolicy request.desired.owner with worldWrite := true }, none⟩

abbrev assignment (run : Request → Option PermissionProtocol.State) : PermissionAssignment Request Nat Nat Access where
  inScope := fun _ => True
  occurred := fun request => ∃ state, run request = some state
  target := Request.target
  phase := Request.phase
  intended := fun request actor resource _ => resource = request.target ∧ actor = request.desired.owner
  actual := fun request actor resource action => resource = request.target ∧
    ∃ state, run request = some state ∧ state.policy.Allows actor action

abbrev critical (run : Request → Option PermissionProtocol.State) : CriticalPermissions Request Nat Nat Access where
  assignment := assignment run
  critical := fun _ => True
  readOrModify := fun _ => True

abbrev installation (run : Request → Option PermissionProtocol.State) : InstallationPermissions Request Nat Nat Access where
  assignment := assignment run
  installedFile := fun _ _ => True
  modifies := fun action => action = .write

abbrev inheritance (run : Request → Option PermissionProtocol.State) : InheritedPermissions Request Nat Nat Access where
  assignment := assignment run
  source := Request.source
  sourcePermissions := fun request => request.sourcePolicy.Allows
  propagated := fun request actor action => ∃ state,
    run request = some state ∧ state.origin = some request.source ∧
      state.policy = request.sourcePolicy ∧ state.policy.Allows actor action
  productDefined := fun request => request.productTemplate = true
  created := fun request => request.operation = .create
  userAware := fun request => request.aware = true
  userInvolved := fun request => request.involved = true

abbrev runtime (run : Request → Option PermissionProtocol.State) : RuntimePermissions Request Nat Nat Access where
  assignment := assignment run
  userSpecified := fun _ => True
  userPolicy := fun request => request.desired.Allows

def installationRequest : Request :=
  ⟨.installation, .create, 1, 2, ⟨0, false, true⟩, securePolicy 0, true, false, false⟩

def runtimeRequest : Request := { installationRequest with phase := .runtime, operation := .assign }

theorem repaired_grants_intended (request actor action)
    (actual : (assignment repaired).actual request actor request.target action) :
    (assignment repaired).intended request actor request.target action := by
  rcases actual with ⟨_, state, produced, allowed⟩
  have equal : (⟨securePolicy request.desired.owner, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
  subst state
  exact ⟨rfl, (securePolicy_allows_iff _ _ _).mp allowed⟩

theorem repaired_excludes_732 (request) : ¬ IncorrectCriticalResourcePermissions (critical repaired) request :=
  intendedGrants_exclude_criticalPermissionFailure (repaired_grants_intended request)

theorem repaired_excludes_276 (request) : ¬ IncorrectDefaultPermissions (installation repaired) request := by
  rintro ⟨_, _, _, _, action, _, everyone, actor, forbidden⟩
  exact forbidden (repaired_grants_intended request actor action (everyone actor))

theorem repaired_excludes_277 (request) : ¬ InsecureInheritedPermissions (inheritance repaired) request := by
  rintro ⟨_, _, _, _, actor, action, _, _, actual, forbidden⟩
  exact forbidden (repaired_grants_intended request actor action actual)

theorem repaired_excludes_278 (request) : ¬ InsecurePreservedInheritedPermissions (inheritance repaired) request := by
  rintro ⟨_, _, _, _, actor, action, _, _, actual, forbidden⟩
  exact forbidden (repaired_grants_intended request actor action actual)

theorem userAssigned_matches_policy (request actor action) :
    (assignment userAssigned).actual request actor request.target action ↔ request.desired.Allows actor action := by
  constructor
  · rintro ⟨_, state, produced, allowed⟩
    have equal : (⟨request.desired, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
    subst state
    exact allowed
  · intro allowed
    exact ⟨rfl, ⟨request.desired, none⟩, rfl, allowed⟩

theorem userAssigned_excludes_279 (request) : ¬ IncorrectExecutionAssignedPermissions (runtime userAssigned) request :=
  userPolicyPreserved_excludes_runtimePermissionFailure (userAssigned_matches_policy request)

theorem world_write_is_276 : IncorrectDefaultPermissions (installation worldWritable) installationRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, rfl, trivial, .write, rfl, ?_, 1, ?_⟩
  · intro actor
    exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro permitted
    have impossible : (1 : Nat) = 0 := permitted.2
    cases impossible

theorem inherited_is_277 : InsecureInheritedPermissions (inheritance inherited) installationRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, rfl, rfl, 1, .write, Or.inr rfl, ?_, ?_, ?_⟩
  · exact ⟨_, rfl, rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro permitted
    have impossible : (1 : Nat) = 0 := permitted.2
    cases impossible

theorem inherited_is_278 : InsecurePreservedInheritedPermissions (inheritance inherited) installationRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, (by decide), (by decide), 1, .write, Or.inr rfl, ?_, ?_, ?_⟩
  · exact ⟨_, rfl, rfl, rfl, Or.inr rfl⟩
  · exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro permitted
    have impossible : (1 : Nat) = 0 := permitted.2
    cases impossible

theorem inherited_is_732 : IncorrectCriticalResourcePermissions (critical inherited) installationRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, trivial, 1, .write, trivial, ?_, ?_⟩
  · exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro permitted
    have impossible : (1 : Nat) = 0 := permitted.2
    cases impossible

theorem runtime_world_write_is_279 : IncorrectExecutionAssignedPermissions (runtime worldWritable) runtimeRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, rfl, trivial, 1, .write, ?_⟩
  intro same
  have permitted := same.mp ⟨rfl, _, rfl, Or.inr rfl⟩
  exact (by decide : ¬ (securePolicy 0).Allows 1 .write) permitted

theorem runtime_is_not_installation : ¬ IncorrectDefaultPermissions (installation worldWritable) runtimeRequest := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem awareness_excludes_278 :
    ¬ InsecurePreservedInheritedPermissions (inheritance inherited) { installationRequest with aware := true } := by
  rintro ⟨_, _, unaware, _⟩
  exact unaware rfl

theorem involvement_excludes_278 :
    ¬ InsecurePreservedInheritedPermissions (inheritance inherited) { installationRequest with involved := true } := by
  rintro ⟨_, _, _, uninvolved, _⟩
  exact uninvolved rfl

theorem non_product_source_excludes_277 :
    ¬ InsecureInheritedPermissions (inheritance inherited) { installationRequest with productTemplate := false } := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem existing_object_excludes_277 :
    ¬ InsecureInheritedPermissions (inheritance inherited) { installationRequest with operation := .copy } := by
  rintro ⟨_, _, _, impossible, _⟩
  cases impossible

theorem assigned_equal_permissions_are_not_inherited :
    ¬ InsecureInheritedPermissions (inheritance worldWritable) installationRequest := by
  rintro ⟨_, _, _, _, _, _, _, ⟨state, produced, propagated, _⟩, _⟩
  have equal : (⟨{ securePolicy 0 with worldWrite := true }, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
  subst state
  cases propagated

theorem no_assignment_no_732 (request) :
    ¬ IncorrectCriticalResourcePermissions (critical (fun _ => none)) request := by
  rintro ⟨_, ⟨_, impossible⟩, _⟩
  cases impossible

theorem user_policy_can_be_insecure :
    ¬ IncorrectExecutionAssignedPermissions (runtime userAssigned)
      { runtimeRequest with desired := ⟨0, false, true⟩ } ∧
        IncorrectCriticalResourcePermissions (critical userAssigned)
          { runtimeRequest with desired := ⟨0, false, true⟩ } := by
  refine ⟨userAssigned_excludes_279 _, trivial, ⟨_, rfl⟩, trivial, 1, .write, trivial, ?_, ?_⟩
  · exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro intended
    have impossible : (1 : Nat) = 0 := intended.2
    cases impossible

theorem security_policy_can_differ_from_user_policy :
    ¬ IncorrectCriticalResourcePermissions (critical repaired)
      { runtimeRequest with desired := ⟨0, false, true⟩ } ∧
        IncorrectExecutionAssignedPermissions (runtime repaired)
          { runtimeRequest with desired := ⟨0, false, true⟩ } := by
  refine ⟨repaired_excludes_732 _, trivial, ⟨_, rfl⟩, rfl, trivial, 1, .write, ?_⟩
  intro same
  rcases same.mpr (Or.inr rfl) with ⟨_, state, produced, allowed⟩
  have equal : (⟨securePolicy 0, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
  subst state
  exact (by decide : ¬ (securePolicy 0).Allows 1 .write) allowed

end CWE.PermissionExamples
