import VulnologyExamples.PermissionAssignmentExamples
import Vulnology.CWE.AuthorizationRules

namespace VulnologyTests.Proofs.PermissionAssignmentExamples__AuthorizationRules

theorem case_732_inherited_write_grant_with_independent_owner_check : (
open CWE CWE.PermissionProtocol CWE.PermissionExamples in
  let m := critical inherited
  let req := installationRequest
  let check : Authorization Nat :=
    ⟨⟨fun _ => True, fun actor => actor = req.desired.owner,
       fun actor => m.assignment.actual req actor req.target .write, fun actor => actor = req.desired.owner⟩,
     fun _ => True, fun actor => some (decide (actor = req.desired.owner))⟩
  IncorrectCriticalResourcePermissions m req ∧ check.access.specified 1 ∧ check.check 1 = some false ∧
    ∀ actor, ¬ ImproperAuthorization check actor
) :=
open CWE CWE.PermissionExamples in
  ⟨inherited_is_732, ⟨rfl, _, rfl, Or.inr rfl⟩, rfl, fun actor =>
    correctAuthorization_excludes_improperAuthorization (Decision.correct_decide (actor = installationRequest.desired.owner))⟩

end VulnologyTests.Proofs.PermissionAssignmentExamples__AuthorizationRules
