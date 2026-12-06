import Vulnology.CWE.ProtectedInputIntegrity

namespace VulnologyTests.Proofs.ProtectedInputIntegrity

theorem case_649_covering_control : (
open CWE CWE.ProtectedInput in ∀ {C : Type} {u : Use C} {c : C}, c ∈ u.controls → u.detectsModification c → ¬ RelianceOnConcealedInputWithoutIntegrity u
) :=
@CWE.ProtectedInput.covered

theorem case_649_unobserved_modification : (
open CWE CWE.ProtectedInput in ∀ {C : Type} {u : Use C} {detected : Prop}, RelianceOnConcealedInputWithoutIntegrity u → (detected → ∃ c ∈ u.controls, u.detectsModification c) → ¬ detected
) :=
@CWE.ProtectedInput.no_detection

theorem case_649_alternative_outcome : (
open CWE CWE.ProtectedInput in ∀ {C V O : Type} {u : Use C} {d : DecisionUse V O} {v : V} {b a : O}, RelianceOnConcealedInputWithoutIntegrity u → v ≠ d.issued → d.run d.issued = some b → d.run v = some a → d.prefers a b → (d.detected v → ∃ c ∈ u.controls, u.detectsModification c) → d.possibleAdvantage
) :=
@CWE.ProtectedInput.alternative_outcome

theorem case_649_only_issued_admissible : (
open CWE CWE.ProtectedInput in ∀ {V O : Type} {d : DecisionUse V O}, (∀ v o, d.run v = some o → v = d.issued) → ¬ d.possibleAdvantage
) :=
@CWE.ProtectedInput.no_alternative

end VulnologyTests.Proofs.ProtectedInputIntegrity
