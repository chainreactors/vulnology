import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.KeyLookup

/-! Executable synthetic implementations of one lookup operation. These examples
bind reference policy, configuration and delivery explicitly; they do not claim
to extract those interpretations from external code or traffic. -/
namespace CWE.KeyLookup.Examples

abbrev Grants := Nat → Nat → Bool

def revoke (grants : Grants) (actor resource : Nat) : Grants :=
  fun subject target => if subject = actor ∧ target = resource then false
    else grants subject target

def delegated : Grants := fun actor resource =>
  actor == resource || (actor == 0 && resource == 1)

def revoked : Grants := revoke delegated 0 1

def good : Implementation Grants Nat Nat Nat where
  lookup := fun _ key => some key
  context := fun state actor _ resource => ⟨state, actor, resource⟩
  check := fun state actor resource => some (state actor resource)
  gate := requireAllow

def wrongResource : Implementation Grants Nat Nat Nat :=
  { good with context := fun state actor _ _ => ⟨state, actor, 0⟩ }

def wrongActor : Implementation Grants Nat Nat Nat :=
  { good with context := fun state _ _ resource => ⟨state, 1, resource⟩ }

def cached (snapshot : Grants) : Implementation Grants Nat Nat Nat :=
  { good with context := fun _ actor _ resource => ⟨snapshot, actor, resource⟩ }

def missingClosed : Implementation Grants Nat Nat Nat :=
  { good with check := fun _ _ _ => none }

def missingOpen : Implementation Grants Nat Nat Nat :=
  { missingClosed with gate := fun _ => true }

def ignoresDenial : Implementation Grants Nat Nat Nat :=
  { good with gate := fun _ => true }

def absentKey : Implementation Grants Nat Nat Nat :=
  { missingOpen with lookup := fun _ _ => none }

/-- In this fixture the independently specified ACL equals the reference ACL.
Only effective access is derived from the lookup implementation. -/
abbrev control (l : Implementation Grants Nat Nat Nat) (state : Grants)
    (actor key : Nat) : AccessControl Nat where
  inScope := fun _ => True
  intended := fun resource => state actor resource = true
  specified := fun resource => state actor resource = true
  effective := fun resource => l.run state actor key = some resource

abbrev authorization (l : Implementation Grants Nat Nat Nat) (state : Grants)
    (actor key : Nat) : Authorization Nat where
  access := control l state actor key
  required := fun resource => l.lookup state key = some resource
  check := l.decision state actor key

abbrev keys (l : Implementation Grants Nat Nat Nat) (state : Grants) : KeyAccess Nat Nat Nat where
  actor := 0
  inScope := True
  original := 0
  replacement := 1
  canModify := fun before after => before = 0 ∧ after = 1
  selects := fun key resource => l.lookup state key = some resource
  belongsTo := fun resource owner => resource = owner
  entitled := fun resource => state 0 resource = true
  accessible := fun key resource => l.run state 0 key = some resource

abbrev staleTracking : PrivilegeManagement Nat Nat Nat where
  operation := .track
  inScope := fun _ => True
  expected := fun actor resource => revoked actor resource = true
  actual := fun actor resource => delegated actor resource = true
  sphere := fun grants actor resource => grants actor resource

/-- A family over every ACL, actor, key and delivered resource, rather than
enumeration of a single repaired request. -/
theorem good_delivers_only_entitled (state : Grants) (actor key resource : Nat)
    (delivery : good.run state actor key = some resource) : state actor resource = true :=
  run_respects_policy good (fun grants actor resource => grants actor resource = true)
    (fun decision => (requireAllow_eq_true_iff decision).mp)
    (fun _ _ _ present => Option.some.inj present)
    state actor (fun _ _ entitled => entitled) delivery

theorem good_excludes_key_bypass (state : Grants) (resource : Nat) :
    ¬ UserControlledKeyBypass (keys good state) resource :=
  enforced_lookup_excludes_key_bypass good state (keys good state)
    (good_delivers_only_entitled state 0) (fun _ _ delivery => delivery) resource

theorem good_authorization_correct (state : Grants) (actor key resource : Nat) :
    ¬ ImproperAuthorization (authorization good state actor key) resource :=
  correctAuthorization_excludes_improperAuthorization
    (bound_check_is_correct good state actor key resource
      (authorization good state actor key) rfl rfl
      ⟨state actor resource, rfl, Iff.rfl⟩)

/-- A cache need not equal current state if every cached grant is still valid.
This premise fails for the revoked grant in the stale-cache counterexample. -/
theorem cached_safe_if_grants_preserved (snapshot state : Grants)
    (preserved : ∀ actor resource, snapshot actor resource = true → state actor resource = true)
    (actor key resource : Nat)
    (delivery : (cached snapshot).run state actor key = some resource) :
    state actor resource = true :=
  run_respects_policy (cached snapshot) (fun grants actor resource => grants actor resource = true)
    (fun decision => (requireAllow_eq_true_iff decision).mp)
    (fun _ _ _ present => Option.some.inj present)
    state actor (fun _ resource entitled => preserved actor resource entitled) delivery

/-- Shared concrete witness construction. Selection and delivery are still
obligations for each implementation; a true check does not substitute for them. -/
theorem bypass_of_delivery (l : Implementation Grants Nat Nat Nat)
    (selection : l.lookup revoked 1 = some 1)
    (delivery : l.run revoked 0 1 = some 1) : UserControlledKeyBypass (keys l revoked) 1 :=
  ⟨trivial, by change (0 : Nat) ≠ 1; decide, ⟨rfl, rfl⟩, selection,
    ⟨1, rfl, by change (1 : Nat) ≠ 0; decide⟩,
    by change ¬ revoked 0 1 = true; decide, delivery⟩

theorem wrong_resource_bypass :
    IncorrectAuthorization (authorization wrongResource revoked 0 1) 1 ∧
      UserControlledKeyBypass (keys wrongResource revoked) 1 :=
  ⟨⟨⟨trivial, rfl⟩, true, rfl, by decide⟩,
    bypass_of_delivery wrongResource rfl (by decide)⟩

theorem wrong_actor_bypass :
    IncorrectAuthorization (authorization wrongActor revoked 0 1) 1 ∧
      UserControlledKeyBypass (keys wrongActor revoked) 1 :=
  ⟨⟨⟨trivial, rfl⟩, true, rfl, by decide⟩,
    bypass_of_delivery wrongActor rfl (by decide)⟩

theorem stale_cache_bypass :
    IncorrectAuthorization (authorization (cached delegated) revoked 0 1) 1 ∧
      UserControlledKeyBypass (keys (cached delegated) revoked) 1 :=
  ⟨⟨⟨trivial, rfl⟩, true, rfl, by decide⟩,
    bypass_of_delivery (cached delegated) rfl (by decide)⟩

theorem stale_tracking_failure : ImproperPrivilegeManagement staleTracking 0 :=
  excessPrivilege_implies_improperPrivilegeManagement
    (capability := 1) trivial (by decide) (by decide)

theorem stale_tracking_reaches_access_failure :
    ImproperAccessControl (control (cached delegated) revoked 0 1) 1 := by
  apply excessPrivilege_with_control_implies_improperAccessControl
    (m := staleTracking) (actor := 0) (control (cached delegated) revoked 0 1)
    trivial Iff.rfl
  · intro grant
    exact (run_eq_some_iff (cached delegated) revoked 0 1 1).mpr
      ⟨rfl, (requireAllow_eq_true_iff _).mpr (congrArg some grant)⟩
  · decide
  · decide

theorem revoked_access_denied : good.run revoked 0 1 = none := by decide

theorem delegation_before_revocation :
    good.run delegated 0 1 = some 1 ∧ ¬ UserControlledKeyBypass (keys good delegated) 1 :=
  ⟨by decide, good_excludes_key_bypass delegated 1⟩

theorem missing_open_bypass :
    MissingAuthorization (authorization missingOpen revoked 0 1) 1 ∧
      UserControlledKeyBypass (keys missingOpen revoked) 1 :=
  ⟨⟨⟨trivial, rfl⟩, rfl⟩, bypass_of_delivery missingOpen rfl (by decide)⟩

theorem missing_closed_is_still_missing :
    MissingAuthorization (authorization missingClosed revoked 0 1) 1 ∧
      ¬ UserControlledKeyBypass (keys missingClosed revoked) 1 := by
  refine ⟨⟨⟨trivial, rfl⟩, rfl⟩, ?_⟩
  apply enforced_lookup_excludes_key_bypass missingClosed revoked (keys missingClosed revoked)
  · intro key resource delivered
    change missingClosed.run revoked 0 key = some resource at delivered
    have denied : missingClosed.run revoked 0 key = none := rfl
    rw [denied] at delivered
    cases delivered
  · exact fun _ _ delivered => delivered

/-- Ignoring a correct denial is an enforcement defect. A binding must not
rewrite the actual check result to true merely because delivery succeeded. -/
theorem ignored_denial_is_enforcement_failure :
    ¬ ImproperAuthorization (authorization ignoresDenial revoked 0 1) 1 ∧
      EnforcementFailure (control ignoresDenial revoked 0 1) 1 ∧
        UserControlledKeyBypass (keys ignoresDenial revoked) 1 :=
  ⟨correctAuthorization_excludes_improperAuthorization
      ⟨false, rfl, by decide⟩,
    ⟨trivial, by decide, by decide, by decide⟩,
    bypass_of_delivery ignoresDenial rfl (by decide)⟩

theorem missing_key_never_delivered (state : Grants) (actor key : Nat) :
    absentKey.run state actor key = none := rfl

end CWE.KeyLookup.Examples
