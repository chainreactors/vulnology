import Vulnology.CWE.AuthorizationRules
import Vulnology.CWE.CWE639AuthorizationBypassUserControlledKey

/-! Synthetic interpretations for semantic boundary tests. All functions are
host-approved inputs to the model, not facts inferred from captures. Request
numbers stand for fully bound actor/resource/action/context/site tuples. -/
namespace CWE.Examples

abbrev restricted : AccessControl Nat where
  inScope := fun _ => True
  intended := fun r => r = 0
  specified := fun r => r = 0
  effective := fun r => r = 0

abbrev misconfigured : AccessControl Nat :=
  { restricted with specified := fun _ => True }

abbrev bypassed : AccessControl Nat :=
  { restricted with effective := fun _ => True }

abbrev missing : Authorization Nat where
  access := bypassed
  required := fun _ => True
  check := fun _ => none

abbrev failClosed : Authorization Nat :=
  { missing with access := restricted }

abbrev wrongAllow : Authorization Nat :=
  { missing with check := fun _ => some true }

abbrev wrongDeny : Authorization Nat :=
  { missing with access := restricted, check := fun _ => some false }

abbrev correct : Authorization Nat :=
  { missing with access := restricted, check := fun r => some (decide (r = 0)) }

abbrev public : Authorization Nat :=
  { missing with required := fun _ => False }

abbrev mixed : Authorization Nat :=
  { missing with check := fun r => if r = 1 then none else some true }

abbrev privilegeStep (operation : PrivilegeOperation) : PrivilegeManagement Nat Nat Nat where
  operation := operation
  inScope := fun _ => True
  expected := fun _ privilege => privilege = 0
  actual := fun _ privilege => privilege = 0 ∨ privilege = 1
  sphere := fun grants actor capability => grants actor capability

/-- An incorrect result whose downstream consumer does not expand access. -/
abbrev containedPrivilegeError : PrivilegeManagement Nat Nat Nat :=
  { privilegeStep .track with sphere := fun _ _ capability => capability = 0 }

abbrev lostPrivilege : PrivilegeManagement Nat Nat Nat :=
  { privilegeStep .modify with actual := fun _ _ => False }

abbrev lostControl : AccessControl Nat :=
  { restricted with specified := fun _ => False, effective := fun _ => False }

abbrev keyLookup : KeyAccess Nat Nat Nat where
  actor := 0
  inScope := True
  original := 10
  replacement := 11
  canModify := fun before after => before = 10 ∧ after = 11
  selects := fun key resource => key = resource
  belongsTo := fun resource owner => resource = 11 ∧ owner = 1
  entitled := fun resource => resource = 10
  accessible := fun key resource => key = resource

abbrev immutableKey : KeyAccess Nat Nat Nat :=
  { keyLookup with canModify := fun _ _ => False }

abbrev delegatedKey : KeyAccess Nat Nat Nat :=
  { keyLookup with entitled := fun _ => True }

abbrev deniedKey : KeyAccess Nat Nat Nat :=
  { keyLookup with accessible := fun _ _ => False }

abbrev unchangedKey : KeyAccess Nat Nat Nat :=
  { keyLookup with replacement := 10 }

/-- This authorization interpretation is explicitly bound to the key lookup. -/
abbrev keyedControl : AccessControl Nat where
  inScope := fun _ => True
  intended := keyLookup.entitled
  specified := keyLookup.entitled
  effective := keyLookup.accessible keyLookup.replacement

abbrev keyCheck : Authorization Nat where
  access := keyedControl
  required := fun _ => True
  check := fun _ => some true

theorem specification_failure_without_observed_access :
    ImproperAccessControl misconfigured 1 ∧
      ¬ UnauthorizedAccess misconfigured 1 := by
  constructor
  · exact Or.inl ⟨trivial, by decide, trivial⟩
  · decide

theorem enforcement_failure : ImproperAccessControl bypassed 1 := by
  exact Or.inr ⟨trivial, by decide, by decide, trivial⟩

theorem missing_is_not_an_exploit :
    MissingAuthorization failClosed 1 ∧
      ¬ ImproperAccessControl failClosed.access 1 := by
  decide

theorem missing_check : MissingAuthorization missing 1 := by decide

theorem incorrect_allowance : IncorrectAuthorization wrongAllow 1 := by
  exact ⟨⟨trivial, trivial⟩, true, rfl, by decide⟩

theorem incorrect_denial :
    IncorrectAuthorization wrongDeny 0 ∧
      ¬ ImproperAccessControl wrongDeny.access 0 := by
  exact ⟨⟨⟨trivial, trivial⟩, false, rfl, by decide⟩, by decide⟩

theorem no_required_check_on_public_resource : ¬ ImproperAuthorization public 1 := by
  exact fun h => h.1.2

theorem correct_check : ¬ ImproperAuthorization correct 1 := by
  apply correctAuthorization_excludes_improperAuthorization
  exact ⟨false, rfl, by decide⟩

theorem product_can_have_both_authorization_defects :
    MissingAuthorization mixed 1 ∧ IncorrectAuthorization mixed 2 := by
  exact ⟨by decide, ⟨⟨trivial, trivial⟩, true, rfl, by decide⟩⟩

theorem privilege_management_failure (operation : PrivilegeOperation) :
    ImproperPrivilegeManagement (privilegeStep operation) 0 := by
  refine ⟨trivial, 1, ?_⟩
  change ¬ ((1 = 0 ∨ 1 = 1) ↔ 1 = 0)
  decide

theorem incorrect_tracking_without_unintended_sphere :
    ¬ ImproperPrivilegeManagement containedPrivilegeError 0 := by
  rintro ⟨_, capability, mismatch⟩
  exact mismatch Iff.rfl

theorem unintended_sphere_can_contract :
    ImproperPrivilegeManagement lostPrivilege 0 ∧
      ¬ ImproperAccessControl lostControl 0 := by
  constructor
  · refine ⟨trivial, 0, ?_⟩
    change ¬ (False ↔ (0 : Nat) = 0)
    decide
  · change ¬ ((True ∧ ¬ (0 : Nat) = 0 ∧ False) ∨
      (True ∧ ¬ (0 : Nat) = 0 ∧ ¬ False ∧ False))
    decide

theorem controlled_key_bypass : UserControlledKeyBypass keyLookup 11 := by
  exact ⟨trivial, by decide, by decide, rfl, ⟨1, by decide⟩, by decide, rfl⟩

theorem key_bypass_is_enforcement_failure : EnforcementFailure keyedControl 11 := by
  decide

theorem key_control_binding : ImproperAccessControl keyedControl 11 :=
  userControlledKeyBypass_with_control_implies_improperAccessControl
    controlled_key_bypass keyedControl trivial Iff.rfl (fun access => access)

theorem immutable_key_is_not_key_bypass : ¬ UserControlledKeyBypass immutableKey 11 :=
  fun h => h.2.2.1

theorem delegation_is_not_key_bypass : ¬ UserControlledKeyBypass delegatedKey 11 :=
  fun h => h.2.2.2.2.2.1 trivial

theorem denied_key_is_not_key_bypass : ¬ UserControlledKeyBypass deniedKey 11 :=
  fun h => h.2.2.2.2.2.2

theorem unchanged_key_is_not_key_bypass : ¬ UserControlledKeyBypass unchangedKey 10 :=
  fun h => h.2.1 rfl

theorem unselected_resource_is_not_key_bypass : ¬ UserControlledKeyBypass keyLookup 12 :=
  fun h => (by decide : (11 : Nat) ≠ 12) h.2.2.2.1

theorem privilege_and_key_defects_can_coexist :
    ImproperPrivilegeManagement (privilegeStep .check) 0 ∧
      UserControlledKeyBypass keyLookup 11 :=
  ⟨privilege_management_failure .check, controlled_key_bypass⟩

theorem key_check_binding : IncorrectAuthorization keyCheck 11 :=
  userControlledKeyBypass_with_check_implies_incorrectAuthorization
    controlled_key_bypass keyCheck trivial trivial Iff.rfl rfl

theorem blocked_execution_does_not_erase_weakness :
    ImproperAccessControl bypassed 1 ∧
      ¬ ExploitedAccessControl bypassed (fun _ => False) 1 := by
  exact ⟨enforcement_failure, fun h => h.1⟩

theorem reference_policy_can_include_non_authorization_controls :
    ImproperAccessControl misconfigured 1 ∧
      ¬ ImproperAuthorization correct 1 :=
  ⟨specification_failure_without_observed_access.1, correct_check⟩

theorem out_of_scope_is_not_a_claim :
    ¬ ImproperAccessControl { bypassed with inScope := fun _ => False } 1 := by
  rintro (h | h)
  · exact h.1
  · exact h.1

end CWE.Examples
