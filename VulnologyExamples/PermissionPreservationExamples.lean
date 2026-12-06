import Vulnology.CWE.PermissionModel
import Vulnology.CWE.PermissionPolicy

namespace CWE.PermissionPreservationExamples

open PermissionProtocol

structure Request where
  operation : PermissionPreservationOperation
  source : Nat
  target : Nat
  sourcePolicy : Policy
  targetOwner : Nat
  deriving DecidableEq

def repaired (request : Request) : Option PermissionProtocol.State :=
  some ⟨request.sourcePolicy.remap request.targetOwner, some request.source⟩

def rawCopy (request : Request) : Option PermissionProtocol.State := some ⟨request.sourcePolicy, some request.source⟩

def stripPermissions (request : Request) : Option PermissionProtocol.State := some ⟨securePolicy request.targetOwner, none⟩

abbrev assignment (run : Request → Option PermissionProtocol.State) : PermissionAssignment Request Nat Nat Access where
  inScope := fun _ => True
  occurred := fun request => ∃ state, run request = some state
  target := Request.target
  phase := fun _ => .runtime
  intended := fun request actor resource _ => resource = request.target ∧ actor = request.targetOwner
  actual := fun request actor resource action => resource = request.target ∧
    ∃ state, run request = some state ∧ state.policy.Allows actor action

abbrev preservation (run : Request → Option PermissionProtocol.State) : PermissionPreservation Request Nat Nat Access where
  assignment := assignment run
  source := Request.source
  operation := Request.operation
  required := fun _ => True
  sourcePermissions := fun request => request.sourcePolicy.Allows
  mapsActor := fun request origin actor => actor = swapActor request.sourcePolicy.owner request.targetOwner origin

abbrev critical (run : Request → Option PermissionProtocol.State) : CriticalPermissions Request Nat Nat Access where
  assignment := assignment run
  critical := fun _ => True
  readOrModify := fun _ => True

theorem repaired_preserves (request actor action) :
    (assignment repaired).actual request actor request.target action ↔
      (preservation repaired).Expected request actor action := by
  constructor
  · rintro ⟨_, state, produced, allowed⟩
    have equal : (⟨request.sourcePolicy.remap request.targetOwner, some request.source⟩ : PermissionProtocol.State) = state :=
      Option.some.inj produced
    subst state
    exact (remap_allows_iff _ _ _ _).mp allowed
  · intro preserved
    exact ⟨rfl, _, rfl, (remap_allows_iff _ _ _ _).mpr preserved⟩

theorem repaired_excludes_281 (request) : ¬ ImproperPermissionPreservation (preservation repaired) request :=
  mappedPermissionsPreserved_excludes_preservationFailure (repaired_preserves request)

def remapRequest : Request := ⟨.copy, 10, 20, securePolicy 1, 2⟩

def worldRequest : Request := ⟨.restore, 10, 20, ⟨1, false, true⟩, 2⟩

theorem wrong_owner_is_281 : ImproperPermissionPreservation (preservation rawCopy) remapRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, trivial, 1, .write, ?_⟩
  intro same
  have expected := same.mp ⟨rfl, _, rfl, Or.inl rfl⟩
  have permitted := (remap_allows_iff _ _ _ _).mpr expected
  exact (by decide : ¬ ((securePolicy 1).remap 2).Allows 1 .write) permitted

theorem removed_grant_is_281 : ImproperPermissionPreservation (preservation stripPermissions) worldRequest := by
  refine ⟨trivial, ⟨_, rfl⟩, trivial, 3, .write, ?_⟩
  intro same
  have expected : (preservation stripPermissions).Expected worldRequest 3 .write :=
    (remap_allows_iff _ _ _ _).mp (Or.inr rfl)
  rcases same.mpr expected with ⟨_, state, produced, allowed⟩
  have equal : (⟨securePolicy 2, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
  subst state
  exact (by decide : ¬ (securePolicy 2).Allows 3 .write) allowed

theorem faithful_but_insecure :
    ¬ ImproperPermissionPreservation (preservation repaired) worldRequest ∧
      IncorrectCriticalResourcePermissions (critical repaired) worldRequest := by
  refine ⟨repaired_excludes_281 _, trivial, ⟨_, rfl⟩, trivial, 3, .write, trivial, ?_, ?_⟩
  · exact ⟨rfl, _, rfl, Or.inr rfl⟩
  · intro intended
    have impossible : (3 : Nat) = 2 := intended.2
    cases impossible

theorem secure_but_not_faithful :
    ¬ IncorrectCriticalResourcePermissions (critical stripPermissions) worldRequest ∧
      ImproperPermissionPreservation (preservation stripPermissions) worldRequest := by
  refine ⟨?_, removed_grant_is_281⟩
  apply intendedGrants_exclude_criticalPermissionFailure
  rintro actor action ⟨_, state, produced, allowed⟩
  have equal : (⟨securePolicy 2, none⟩ : PermissionProtocol.State) = state := Option.some.inj produced
  subst state
  exact ⟨rfl, (securePolicy_allows_iff _ _ _).mp allowed⟩

theorem no_requirement_no_281 (request) :
    ¬ ImproperPermissionPreservation { preservation rawCopy with required := fun _ => False } request := by
  rintro ⟨_, _, impossible, _⟩
  exact impossible

end CWE.PermissionPreservationExamples
