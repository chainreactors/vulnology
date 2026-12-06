import Vulnology.CWE.AccessControl

namespace VulnologyTests.Proofs.AccessControl

theorem specification_failure : (
open CWE CWE.Examples in ImproperAccessControl misconfigured 1 ∧ ¬ UnauthorizedAccess misconfigured 1
) :=
CWE.Examples.specification_failure_without_observed_access

theorem enforcement_failure : (
open CWE CWE.Examples in ImproperAccessControl bypassed 1
) :=
CWE.Examples.enforcement_failure

theorem missing_without_exploit : (
open CWE CWE.Examples in MissingAuthorization failClosed 1 ∧ ¬ ImproperAccessControl failClosed.access 1
) :=
CWE.Examples.missing_is_not_an_exploit

theorem missing_check : (
open CWE CWE.Examples in MissingAuthorization missing 1
) :=
CWE.Examples.missing_check

theorem incorrect_allow : (
open CWE CWE.Examples in IncorrectAuthorization wrongAllow 1
) :=
CWE.Examples.incorrect_allowance

theorem incorrect_deny : (
open CWE CWE.Examples in IncorrectAuthorization wrongDeny 0 ∧ ¬ ImproperAccessControl wrongDeny.access 0
) :=
CWE.Examples.incorrect_denial

theorem public_resource : (
open CWE CWE.Examples in ¬ ImproperAuthorization public 1
) :=
CWE.Examples.no_required_check_on_public_resource

theorem correct_check : (
open CWE CWE.Examples in ¬ ImproperAuthorization correct 1
) :=
CWE.Examples.correct_check

theorem authorization_overlap : (
open CWE CWE.Examples in MissingAuthorization mixed 1 ∧ IncorrectAuthorization mixed 2
) :=
CWE.Examples.product_can_have_both_authorization_defects

theorem tracking_contained : (
open CWE CWE.Examples in ¬ ImproperPrivilegeManagement containedPrivilegeError 0
) :=
CWE.Examples.incorrect_tracking_without_unintended_sphere

theorem key_bypass : (
open CWE CWE.Examples in UserControlledKeyBypass keyLookup 11
) :=
CWE.Examples.controlled_key_bypass

theorem immutable_key : (
open CWE CWE.Examples in ¬ UserControlledKeyBypass immutableKey 11
) :=
CWE.Examples.immutable_key_is_not_key_bypass

theorem delegated_key : (
open CWE CWE.Examples in ¬ UserControlledKeyBypass delegatedKey 11
) :=
CWE.Examples.delegation_is_not_key_bypass

theorem denied_key : (
open CWE CWE.Examples in ¬ UserControlledKeyBypass deniedKey 11
) :=
CWE.Examples.denied_key_is_not_key_bypass

theorem unchanged_key : (
open CWE CWE.Examples in ¬ UserControlledKeyBypass unchangedKey 10
) :=
CWE.Examples.unchanged_key_is_not_key_bypass

theorem unselected_resource : (
open CWE CWE.Examples in ¬ UserControlledKeyBypass keyLookup 12
) :=
CWE.Examples.unselected_resource_is_not_key_bypass

theorem privilege_key_overlap : (
open CWE CWE.Examples in ImproperPrivilegeManagement (privilegeStep .check) 0 ∧ UserControlledKeyBypass keyLookup 11
) :=
CWE.Examples.privilege_and_key_defects_can_coexist

theorem bound_key_check : (
open CWE CWE.Examples in IncorrectAuthorization keyCheck 11
) :=
CWE.Examples.key_check_binding

theorem unobserved_weakness : (
open CWE CWE.Examples in ImproperAccessControl bypassed 1 ∧ ¬ ExploitedAccessControl bypassed (fun _ => False) 1
) :=
CWE.Examples.blocked_execution_does_not_erase_weakness

theorem pillar_broader_than_authz : (
open CWE CWE.Examples in ImproperAccessControl misconfigured 1 ∧ ¬ ImproperAuthorization correct 1
) :=
CWE.Examples.reference_policy_can_include_non_authorization_controls

theorem outside_scope : (
open CWE CWE.Examples in ¬ ImproperAccessControl { bypassed with inScope := fun _ => False } 1
) :=
CWE.Examples.out_of_scope_is_not_a_claim

theorem privilege_assign : (
CWE.ImproperPrivilegeManagement (CWE.Examples.privilegeStep .assign) 0
) :=
CWE.Examples.privilege_management_failure .assign

theorem privilege_modify : (
CWE.ImproperPrivilegeManagement (CWE.Examples.privilegeStep .modify) 0
) :=
CWE.Examples.privilege_management_failure .modify

theorem privilege_track : (
CWE.ImproperPrivilegeManagement (CWE.Examples.privilegeStep .track) 0
) :=
CWE.Examples.privilege_management_failure .track

theorem privilege_check : (
CWE.ImproperPrivilegeManagement (CWE.Examples.privilegeStep .check) 0
) :=
CWE.Examples.privilege_management_failure .check

theorem privilege_contraction : (
CWE.ImproperPrivilegeManagement CWE.Examples.lostPrivilege 0 ∧ ¬ CWE.ImproperAccessControl CWE.Examples.lostControl 0
) :=
CWE.Examples.unintended_sphere_can_contract

theorem bound_key_control : (
CWE.ImproperAccessControl CWE.Examples.keyedControl 11
) :=
CWE.Examples.key_control_binding

theorem key_enforcement_attribution : (
CWE.EnforcementFailure CWE.Examples.keyedControl 11
) :=
CWE.Examples.key_bypass_is_enforcement_failure

theorem lookup_policy_safety : (
∀ state actor key resource, CWE.KeyLookup.Examples.good.run state actor key = some resource → state actor resource = true
) :=
CWE.KeyLookup.Examples.good_delivers_only_entitled

theorem lookup_excludes_bypass : (
∀ state resource, ¬ CWE.UserControlledKeyBypass (CWE.KeyLookup.Examples.keys CWE.KeyLookup.Examples.good state) resource
) :=
CWE.KeyLookup.Examples.good_excludes_key_bypass

theorem lookup_correct_check : (
∀ state actor key resource, ¬ CWE.ImproperAuthorization (CWE.KeyLookup.Examples.authorization CWE.KeyLookup.Examples.good state actor key) resource
) :=
CWE.KeyLookup.Examples.good_authorization_correct

theorem cache_grants_preserved : (
∀ snapshot state, (∀ actor resource, snapshot actor resource = true → state actor resource = true) → ∀ actor key resource, (CWE.KeyLookup.Examples.cached snapshot).run state actor key = some resource → state actor resource = true
) :=
CWE.KeyLookup.Examples.cached_safe_if_grants_preserved

theorem wrong_resource_bypass : (
open CWE CWE.KeyLookup.Examples in IncorrectAuthorization (authorization wrongResource revoked 0 1) 1 ∧ UserControlledKeyBypass (keys wrongResource revoked) 1
) :=
CWE.KeyLookup.Examples.wrong_resource_bypass

theorem wrong_actor_bypass : (
open CWE CWE.KeyLookup.Examples in IncorrectAuthorization (authorization wrongActor revoked 0 1) 1 ∧ UserControlledKeyBypass (keys wrongActor revoked) 1
) :=
CWE.KeyLookup.Examples.wrong_actor_bypass

theorem stale_cache_bypass : (
open CWE CWE.KeyLookup.Examples in IncorrectAuthorization (authorization (cached delegated) revoked 0 1) 1 ∧ UserControlledKeyBypass (keys (cached delegated) revoked) 1
) :=
CWE.KeyLookup.Examples.stale_cache_bypass

theorem stale_tracking_failure : (
CWE.ImproperPrivilegeManagement CWE.KeyLookup.Examples.staleTracking 0
) :=
CWE.KeyLookup.Examples.stale_tracking_failure

theorem stale_tracking_access : (
open CWE CWE.KeyLookup.Examples in ImproperAccessControl (control (cached delegated) revoked 0 1) 1
) :=
CWE.KeyLookup.Examples.stale_tracking_reaches_access_failure

theorem revoked_access_denied : (
CWE.KeyLookup.Examples.good.run CWE.KeyLookup.Examples.revoked 0 1 = none
) :=
CWE.KeyLookup.Examples.revoked_access_denied

theorem delegation_before_revocation : (
open CWE CWE.KeyLookup.Examples in good.run delegated 0 1 = some 1 ∧ ¬ UserControlledKeyBypass (keys good delegated) 1
) :=
CWE.KeyLookup.Examples.delegation_before_revocation

theorem missing_open_bypass : (
open CWE CWE.KeyLookup.Examples in MissingAuthorization (authorization missingOpen revoked 0 1) 1 ∧ UserControlledKeyBypass (keys missingOpen revoked) 1
) :=
CWE.KeyLookup.Examples.missing_open_bypass

theorem missing_closed_defect : (
open CWE CWE.KeyLookup.Examples in MissingAuthorization (authorization missingClosed revoked 0 1) 1 ∧ ¬ UserControlledKeyBypass (keys missingClosed revoked) 1
) :=
CWE.KeyLookup.Examples.missing_closed_is_still_missing

theorem ignored_denial_enforcement : (
open CWE CWE.KeyLookup.Examples in ¬ ImproperAuthorization (authorization ignoresDenial revoked 0 1) 1 ∧ EnforcementFailure (control ignoresDenial revoked 0 1) 1 ∧ UserControlledKeyBypass (keys ignoresDenial revoked) 1
) :=
CWE.KeyLookup.Examples.ignored_denial_is_enforcement_failure

theorem missing_key_no_delivery : (
∀ state actor key, CWE.KeyLookup.Examples.absentKey.run state actor key = none
) :=
CWE.KeyLookup.Examples.missing_key_never_delivered

theorem case_862_required_check_parent : (
open CWE in ∀ {R : Type} {a : Authorization R} {r : R}, MissingAuthorization a r → ImproperAuthorization a r
) :=
@CWE.missingAuthorization_implies_improperAuthorization

theorem case_863_incorrect_check_parent : (
open CWE in ∀ {R : Type} {a : Authorization R} {r : R}, IncorrectAuthorization a r → ImproperAuthorization a r
) :=
@CWE.incorrectAuthorization_implies_improperAuthorization

theorem case_862_fail_open_parent : (
open CWE in ∀ {R : Type} {a : Authorization R} {r : R}, MissingAuthorization a r → ¬ a.access.intended r → (a.check r = none → a.access.effective r) → ImproperAccessControl a.access r
) :=
@CWE.missingAuthorization_failOpen_implies_improperAccessControl

theorem case_863_enforced_allow_parent : (
open CWE in ∀ {R : Type} {a : Authorization R} {r : R}, IncorrectAuthorization a r → a.check r = some true → (a.check r = some true → a.access.effective r) → ImproperAccessControl a.access r
) :=
@CWE.incorrectAllowance_implies_improperAccessControl

theorem case_285_effective_grant_parent : (
open CWE in ∀ {R : Type} {a : Authorization R} {r : R}, ImproperAuthorization a r → ¬ a.access.intended r → a.access.effective r → ImproperAccessControl a.access r
) :=
fun h unintended effective => CWE.unauthorizedAccess_implies_improperAccessControl ⟨h.1.1, unintended, effective⟩

theorem case_285_fail_closed_boundary : (
open CWE CWE.Examples in ImproperAuthorization failClosed 1 ∧ ¬ ImproperAccessControl failClosed.access 1
) :=
⟨CWE.missingAuthorization_implies_improperAuthorization CWE.Examples.missing_is_not_an_exploit.1, CWE.Examples.missing_is_not_an_exploit.2⟩

theorem case_639_bound_check_parent : (
open CWE in ∀ {A K R : Type} {k : KeyAccess A K R} {r : R}, UserControlledKeyBypass k r → ∀ (a : Authorization R), a.access.inScope r → a.required r → (a.access.intended r ↔ k.entitled r) → a.check r = some true → IncorrectAuthorization a r
) :=
@CWE.userControlledKeyBypass_with_check_implies_incorrectAuthorization

theorem case_639_missing_check_without_863 : (
open CWE CWE.KeyLookup.Examples in UserControlledKeyBypass (keys missingOpen revoked) 1 ∧ ¬ IncorrectAuthorization (authorization missingOpen revoked 0 1) 1
) :=
⟨CWE.KeyLookup.Examples.missing_open_bypass.2, CWE.missing_and_incorrect_exclusive_at_same_check CWE.KeyLookup.Examples.missing_open_bypass.1⟩

theorem case_639_bound_control_parent : (
open CWE in ∀ {A K R : Type} {k : KeyAccess A K R} {r : R}, UserControlledKeyBypass k r → ∀ (c : AccessControl R), c.inScope r → (c.intended r ↔ k.entitled r) → (k.accessible k.replacement r → c.effective r) → ImproperAccessControl c r
) :=
@CWE.userControlledKeyBypass_with_control_implies_improperAccessControl

theorem case_269_excess_capability_parent : (
open CWE in ∀ {A P C : Type} {m : PrivilegeManagement A P C} {actor : A} {cap : C} (c : AccessControl C), m.inScope actor → c.inScope cap → (c.intended cap ↔ m.sphere m.expected actor cap) → (m.sphere m.actual actor cap → c.effective cap) → m.sphere m.actual actor cap → ¬ m.sphere m.expected actor cap → ImproperPrivilegeManagement m actor ∧ ImproperAccessControl c cap
) :=
open CWE in fun c scope target policy effective actual unintended => ⟨excessPrivilege_implies_improperPrivilegeManagement scope actual unintended, excessPrivilege_with_control_implies_improperAccessControl c target policy effective actual unintended⟩

theorem case_285_without_862 : (
open CWE CWE.Examples in ImproperAuthorization mixed 2 ∧ ¬ MissingAuthorization mixed 2
) :=
open CWE CWE.Examples in let wrong := product_can_have_both_authorization_defects.2; ⟨incorrectAuthorization_implies_improperAuthorization wrong, fun absent => missing_and_incorrect_exclusive_at_same_check absent wrong⟩

theorem case_285_without_863 : (
open CWE CWE.Examples in ImproperAuthorization mixed 1 ∧ ¬ IncorrectAuthorization mixed 1
) :=
open CWE CWE.Examples in let absent := product_can_have_both_authorization_defects.1; ⟨missingAuthorization_implies_improperAuthorization absent, missing_and_incorrect_exclusive_at_same_check absent⟩

theorem case_639_authenticated_gate_still_needs_resource_entitlement : (
open CWE in ∀ {A K R : Type} {k : KeyAccess A K R} {r : R} (signedIn : A → Prop), UserControlledKeyBypass {k with accessible := fun key resource => signedIn k.actor ∧ k.accessible key resource} r ↔ signedIn k.actor ∧ UserControlledKeyBypass k r
) :=
open CWE in by
  intros
  simp only [UserControlledKeyBypass]
  constructor
  · rintro ⟨scope, changed, edit, selects, owner, lacks, session, access⟩
    exact ⟨session, scope, changed, edit, selects, owner, lacks, access⟩
  · rintro ⟨session, scope, changed, edit, selects, owner, lacks, access⟩
    exact ⟨scope, changed, edit, selects, owner, lacks, session, access⟩

theorem case_269_correct_output_at_the_managed_actor : (
open CWE in ∀ {A P C : Type} {m : PrivilegeManagement A P C}, m.actual = m.expected → ∀ actor, ¬ ImproperPrivilegeManagement m actor
) :=
@CWE.correctPrivilegeResult_excludes_improperPrivilegeManagement

end VulnologyTests.Proofs.AccessControl
