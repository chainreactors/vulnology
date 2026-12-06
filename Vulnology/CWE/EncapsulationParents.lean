import Vulnology.CWE.Encapsulation
import Vulnology.Mod.CodingStandards
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE.Encapsulation

/-- A project may adopt declaration encapsulation as a development rule. Its
scope, approval and classification belong to the project. The inspector itself
uses the same source-level verdict as the declaration assessment. -/
def MemberSurface.codingRule (id : String) (applies : MemberSurface → Bool) :
    Conventions.Rule MemberSurface Nat Empty :=
  ⟨id, .general, applies, fun s => .ok (if s.violated then [s.site] else [])⟩

theorem MemberSurface.codingRule_iff (s : MemberSurface) (id applies) :
    (codingRule id applies).violated s ↔ applies s = true ∧ InsufficientEncapsulation s.boundary := by
  rw [← violated_iff]
  cases h : applies s <;> cases v : s.violated <;>
    simp [codingRule, Conventions.Rule.violated, Conventions.Rule.check, h, v, Except.mapError, Except.toOption]

theorem MemberSurface.approved_coding_violation (m : CodingStandards.Model MemberSurface Nat Empty)
    (id applies) (approved : codingRule id applies ∈ m.assessment.approved)
    (coding : m.isDevelopmentRule (codingRule id applies)) (applicable : applies m.assessment.artifact = true)
    (violation : InsufficientEncapsulation m.assessment.artifact.boundary) :
    ImproperAdherenceToCodingStandards m :=
  ⟨codingRule id applies, approved, coding, (codingRule_iff _ _ _).mpr ⟨applicable, violation⟩⟩

/-- Interpret public/private declarations at one independently observed
permission-setting event. Both authority premises concern the same grantee,
action and resource. No execution event is derived from a declaration. -/
theorem criticalPublic_permission_assignment {d : DataDeclarations Resource} {resource : Resource}
    (bad : CriticalDataElementDeclaredPublic d resource) (p : CriticalPermissions Event Actor Resource Action)
    (event : Event) (actor : Actor) (action : Action) (scope : p.assignment.inScope event)
    (occurred : p.assignment.occurred event) (target : p.assignment.target event = resource)
    (critical : d.critical resource → p.critical resource) (mode : p.readOrModify action)
    (publicGrant : d.declaredPublic resource → p.assignment.actual event actor resource action)
    (privatePolicy : d.requiredPrivate resource → ¬ p.assignment.intended event actor resource action) :
    IncorrectCriticalResourcePermissions p event := by
  refine ⟨scope, occurred, target ▸ critical bad.1, actor, action, mode, ?_⟩
  unfold PermissionAssignment.UnintendedGrant
  rw [target]
  exact ⟨publicGrant bad.2.2, privatePolicy bad.2.1⟩

end CWE.Encapsulation
