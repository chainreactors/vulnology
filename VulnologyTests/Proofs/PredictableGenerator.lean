import Vulnology.CWE.PredictableGenerator

namespace VulnologyTests.Proofs.PredictableGenerator

theorem case_1241_to_330 : (
open CWE in ∀ {S A V Q : Type} {m : RandomScheme S A} {s : S} {r : AlgorithmOutput S A V} {p : PredictionLimit A Q} {u : RandomUse S A}, UseOfPredictableAlgorithmInRandomNumberGenerator m s r p → u.relies s → (∀ a v, m.applied s a → r.pseudorandom a → r.emitted s a v → u.consumes s a) → (∀ a, m.applied s a → p.shortfall a → ¬ u.adequate s a) → UseOfInsufficientlyRandomValues m s u
) :=
fun bad relies consumes quality => CWE.AlgorithmOutput.to_security_use bad relies consumes quality

end VulnologyTests.Proofs.PredictableGenerator
