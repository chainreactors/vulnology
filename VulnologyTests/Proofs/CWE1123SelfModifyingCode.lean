import Vulnology.CWE.CWE1123SelfModifyingCode

namespace VulnologyTests.Proofs.CWE1123SelfModifyingCode

theorem case_1123_to_1120_measure : (
open CWE in ∀ {E O R : Type} [DecidableEq E] [DecidableEq O] [DecidableEq R] (p : SelfModifyingCode.Approval O) (xs : List (SelfModifyingCode.Observation E O R)), ExcessiveUseOfSelfModifyingCode p xs ↔ ExcessiveCodeComplexity (SelfModifyingCode.count p.owner) (fun a b => b < a) xs p.maximum
) :=
fun p xs => Iff.rfl

end VulnologyTests.Proofs.CWE1123SelfModifyingCode
