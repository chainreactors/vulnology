import Vulnology.CWE.StrutsMemberVisibility
import Vulnology.CWE.CWE732CriticalResourcePermissions

namespace CWE.Struts

theorem member_to_permissions {used form : O → Prop} {field : MemberField O} {visibility}
    {p : CriticalPermissions E A R B} {e : E} (bad : NonPrivateFieldInUsedActionForm used form field visibility)
    (scope : p.assignment.inScope e) (assignment : used field.owner → form field.owner → p.assignment.occurred e)
    (critical : p.critical (p.assignment.target e)) (exposure : visibility ≠ some .privateAccess →
      ∃ a b, p.readOrModify b ∧ p.assignment.UnintendedGrant e a b) : IncorrectCriticalResourcePermissions p e :=
  ⟨scope,assignment bad.1 bad.2.1,critical,exposure bad.2.2⟩

def intentionalMemberGrants : CriticalPermissions Unit Unit Unit Unit :=
  ⟨⟨fun _ => True,fun _ => True,fun _ => (),fun _ => .installation,
    fun _ _ _ _ => True,fun _ _ _ _ => True⟩,fun _ => True,fun _ => True⟩

theorem intentional_member : NonPrivateFieldInUsedActionForm (fun _ => True) (fun _ => True)
    (⟨(),false,false⟩ : MemberField Unit) none ∧ ¬ IncorrectCriticalResourcePermissions intentionalMemberGrants () :=
  ⟨⟨trivial,trivial,by decide⟩,intendedGrants_exclude_criticalPermissionFailure (fun _ _ _ => trivial)⟩

end CWE.Struts
