import Vulnology.CWE.OperatorApplicationModel

namespace VulnologyTests.Proofs.OperatorApplicationModel

theorem case_481_to_480_substituted_role : (
open CWE in ∀ {S Op C R : Type} (m : OperatorLogic S Op C R) (s : S),
  m.accidental s → m.securityRelevant s →
  (∀ a b c r, m.applied s a c r → m.intended s c b → m.role a = .assignment → m.role b = .comparison → m.changesLogic s c a b) →
  AssignmentInsteadOfComparison m.toOperatorApplication s → IncorrectOperator m s
) :=
open CWE in fun m s accidental relevant changes ⟨scope, a, b, context, result, applied, intended, actualRole, intendedRole⟩ =>
  OperatorLogic.of_substitution (m := m) scope accidental relevant applied intended
    (fun same => by subst b; rw [actualRole] at intendedRole; cases intendedRole)
    (changes a b context result applied intended actualRole intendedRole)

theorem case_482_to_480_substituted_role : (
open CWE in ∀ {S Op C R : Type} (m : OperatorLogic S Op C R) (s : S),
  m.accidental s → m.securityRelevant s →
  (∀ a b c r, m.applied s a c r → m.intended s c b → m.role a = .comparison → m.role b = .assignment → m.changesLogic s c a b) →
  ComparisonInsteadOfAssignment m.toOperatorApplication s → IncorrectOperator m s
) :=
open CWE in fun m s accidental relevant changes ⟨scope, a, b, context, result, applied, intended, actualRole, intendedRole⟩ =>
  OperatorLogic.of_substitution (m := m) scope accidental relevant applied intended
    (fun same => by subst b; rw [actualRole] at intendedRole; cases intendedRole)
    (changes a b context result applied intended actualRole intendedRole)

end VulnologyTests.Proofs.OperatorApplicationModel
