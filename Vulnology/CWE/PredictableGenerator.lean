import Vulnology.CWE.OutputPredictability

namespace CWE

structure AlgorithmOutput (Site Algorithm Value : Type) where
  pseudorandom : Algorithm → Prop
  emitted : Site → Algorithm → Value → Prop

/-- The prediction assessment fixes the observations available before the draw,
the allowed work, and the criterion for a successful forecast of this algorithm. -/
def UseOfPredictableAlgorithmInRandomNumberGenerator {S A V Q : Type}
    (m : RandomScheme S A) (s : S) (r : AlgorithmOutput S A V) (prediction : PredictionLimit A Q) : Prop :=
  m.Failure s fun a => r.pseudorandom a ∧ (∃ v, r.emitted s a v) ∧ prediction.shortfall a

namespace AlgorithmOutput

theorem to_security_use {S A V Q : Type} {m : RandomScheme S A} {s : S} {r : AlgorithmOutput S A V}
    {prediction : PredictionLimit A Q} {use : RandomUse S A}
    (bad : UseOfPredictableAlgorithmInRandomNumberGenerator m s r prediction) (depends : use.relies s)
    (consumed : ∀ a v, m.applied s a → r.pseudorandom a → r.emitted s a v → use.consumes s a)
    (quality : ∀ a, m.applied s a → prediction.shortfall a → ¬ use.adequate s a) :
    UseOfInsufficientlyRandomValues m s use := by
  apply RandomScheme.securityUse_of_failure bad depends
  rintro a applied ⟨pseudo,⟨v,emitted⟩,forecast⟩
  exact ⟨consumed a v applied pseudo emitted, quality a applied forecast⟩

end AlgorithmOutput
end CWE
