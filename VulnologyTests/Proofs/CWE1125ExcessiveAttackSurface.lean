import Vulnology.CWE.CWE1125ExcessiveAttackSurface

namespace VulnologyTests.Proofs.CWE1125ExcessiveAttackSurface

theorem case_1125_to_1120_measure : (
open CWE in ∀ {I K : Type} [DecidableEq I] [DecidableEq K] (p : AttackSurface.Approval K) (xs : List (AttackSurface.Interface I K)), ExcessiveAttackSurface p xs ↔ ExcessiveCodeComplexity (AttackSurface.measure p) (fun a b => b < a) xs p.maximum
) :=
fun p xs => Iff.rfl

end VulnologyTests.Proofs.CWE1125ExcessiveAttackSurface
