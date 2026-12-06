import Vulnology.CWE.StrutsMemberPermissions

namespace VulnologyTests.Proofs.StrutsMemberPermissions

theorem case_608_to_732 : (
open CWE CWE.Struts in ∀ {O E A R B : Type} {used form : O → Prop} {field : MemberField O} {visibility : Option Encapsulation.Visibility} {p : CriticalPermissions E A R B} {e : E}, NonPrivateFieldInUsedActionForm used form field visibility → p.assignment.inScope e → (used field.owner → form field.owner → p.assignment.occurred e) → p.critical (p.assignment.target e) → (visibility ≠ some .privateAccess → ∃ a b, p.readOrModify b ∧ p.assignment.UnintendedGrant e a b) → IncorrectCriticalResourcePermissions p e
) :=
fun bad scope assigned critical exposed => CWE.Struts.member_to_permissions bad scope assigned critical exposed

theorem case_608_intentional_member : (
open CWE CWE.Struts in NonPrivateFieldInUsedActionForm (fun _ => True) (fun _ => True) (⟨(),false,false⟩ : MemberField Unit) none ∧ ¬ IncorrectCriticalResourcePermissions intentionalMemberGrants ()
) :=
CWE.Struts.intentional_member

end VulnologyTests.Proofs.StrutsMemberPermissions
