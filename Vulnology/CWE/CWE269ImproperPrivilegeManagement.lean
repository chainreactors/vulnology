import Vulnology.CWE.AuthorizationRules

/-! CWE-269, Class. Assign/modify/track/check privileges incorrectly, creating
an unintended sphere of control. Compare the SAME downstream interpretation of
expected and actual operation outputs. No role hierarchy or vertical-only
restriction is assumed. See semantics.md for the stage-specific obligations. -/
namespace CWE

abbrev ImproperPrivilegeManagement (m : PrivilegeManagement Actor Privilege Capability)
    (actor : Actor) : Prop :=
  m.inScope actor ∧
    ∃ capability, ¬ (m.sphere m.actual actor capability ↔
      m.sphere m.expected actor capability)

/-- An excess grant is a specialization of an unintended sphere. A management
error that only removes capabilities does not establish unauthorized access. -/
theorem excessPrivilege_implies_improperPrivilegeManagement
    {m : PrivilegeManagement Actor Privilege Capability} {actor : Actor}
    {capability : Capability} (scope : m.inScope actor)
    (actual : m.sphere m.actual actor capability)
    (unintended : ¬ m.sphere m.expected actor capability) :
    ImproperPrivilegeManagement m actor :=
  ⟨scope, capability, fun same => unintended (same.mp actual)⟩

/-- Bind the privilege interpretation to the real access model. Configuration
is supplied by that model; it is not fabricated from a downstream capability. -/
theorem excessPrivilege_with_control_implies_improperAccessControl
    {m : PrivilegeManagement Actor Privilege Capability} {actor : Actor}
    {capability : Capability} (c : AccessControl Capability)
    (scope : c.inScope capability)
    (policy : c.intended capability ↔ m.sphere m.expected actor capability)
    (effective : m.sphere m.actual actor capability → c.effective capability)
    (actual : m.sphere m.actual actor capability)
    (unintended : ¬ m.sphere m.expected actor capability) :
    ImproperAccessControl c capability :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨scope, fun permitted => unintended (policy.mp permitted), effective actual⟩

theorem improperPrivilegeManagement_requires_incorrect_result
    {m : PrivilegeManagement Actor Privilege Capability} {actor : Actor}
    (h : ImproperPrivilegeManagement m actor) : m.actual ≠ m.expected := by
  intro correct
  rcases h.2 with ⟨capability, mismatch⟩
  rw [correct] at mismatch
  exact mismatch Iff.rfl

theorem correctPrivilegeResult_excludes_improperPrivilegeManagement
    {m : PrivilegeManagement Actor Privilege Capability}
    (correct : m.actual = m.expected) (actor : Actor) :
    ¬ ImproperPrivilegeManagement m actor := by
  exact fun h => improperPrivilegeManagement_requires_incorrect_result h correct

end CWE
