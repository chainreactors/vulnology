import Vulnology.CWE.EncapsulationParents

namespace CWE.Encapsulation.ParentExamples

def project (s : MemberSurface) (applies : Bool) : CodingStandards.Model MemberSurface Nat Empty :=
  CodingStandards.ofDevelopmentRules ⟨s, .sourceCode, [MemberSurface.codingRule "member visibility" (fun _ => applies)]⟩

theorem project_iff (s : MemberSurface) (applies : Bool) :
    ImproperAdherenceToCodingStandards (project s applies) ↔ applies = true ∧ InsufficientEncapsulation s.boundary := by
  simp [ImproperAdherenceToCodingStandards, Conventions.Assessment.violatesRules, project,
    CodingStandards.ofDevelopmentRules, MemberSurface.codingRule_iff]

/-- In this explicit interpretation the event argument records whether an
assignment actually occurred. The fixture models a single read authority. -/
def permissions (d : DataDeclaration) : CriticalPermissions Bool Unit Nat Unit where
  assignment := {
    inScope := fun _ => True
    occurred := fun observed => observed = true
    target := fun _ => d.site
    phase := fun _ => .runtime
    actual := fun _ _ site _ => d.model.declaredPublic site
    intended := fun _ _ site _ => ¬ d.model.requiredPrivate site
  }
  critical := d.model.critical
  readOrModify := fun _ => True

theorem observed_grant (d : DataDeclaration) (bad : CriticalDataElementDeclaredPublic d.model d.site) :
    IncorrectCriticalResourcePermissions (permissions d) true :=
  criticalPublic_permission_assignment bad (permissions d) true () () trivial rfl rfl
    id trivial id (fun required intended => intended required)

theorem no_observed_grant (d : DataDeclaration) : ¬ IncorrectCriticalResourcePermissions (permissions d) false :=
  fun h => Bool.noConfusion h.2.1

end CWE.Encapsulation.ParentExamples
