import Vulnology.CWE.CWE1090CrossClassMemberAccess
import Vulnology.CWE.EncapsulationObservations

namespace VulnologyTests.Proofs.CWE1090CrossClassMemberAccess__EncapsulationObservations

theorem case_1090_to_1061_member_visible_to_caller : (
open CWE CWE.Encapsulation in ∀ {C M Field S : Type} [DecidableEq C] [DecidableEq M]
    (accesses : List (ClassRelations.DataMemberAccess C M Field S)) (method : M)
    (policy : Detail Field M → C → Prop),
  (∀ a ∈ accesses, a.method = method → a.owner ≠ a.targetOwner → policy (.representation a.member) a.owner) →
  MethodContainingAccessOfMemberFromAnotherClass accesses method →
  InsufficientEncapsulation (Boundary.observed accesses (fun a => some (.representation a.member)) (·.owner) policy)
) :=
open CWE in fun accesses method policy privateField ⟨a, member, atMethod, foreign⟩ =>
  ⟨_, _, privateField a member atMethod foreign, a, member, rfl, rfl⟩

end VulnologyTests.Proofs.CWE1090CrossClassMemberAccess__EncapsulationObservations
