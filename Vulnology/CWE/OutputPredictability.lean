import Vulnology.CWE.RandomScheme

namespace CWE

/-- A measurement is scoped to a particular observer and the information available
before generation. The product requirement specifies which readings exceed its limit. -/
structure PredictionLimit (Law Reading : Type) where
  measured : Law → Reading → Prop
  exceeds : Reading → Prop

def PredictionLimit.shortfall (r : PredictionLimit L Q) (law : L) : Prop :=
  ∃ q, r.measured law q ∧ r.exceeds q

def GenerationOfPredictableNumbersOrIdentifiers (m : RandomScheme S L) (s : S)
    (r : PredictionLimit L Q) : Prop := m.Failure s r.shortfall

theorem PredictionLimit.to_security_use {m : RandomScheme S L} {s : S} {r : PredictionLimit L Q}
    {use : RandomUse S L} (bad : GenerationOfPredictableNumbersOrIdentifiers m s r)
    (relies : use.relies s)
    (link : ∀ law, m.applied s law → r.shortfall law → use.consumes s law ∧ ¬ use.adequate s law) :
    UseOfInsufficientlyRandomValues m s use := RandomScheme.securityUse_of_failure bad relies link

theorem PredictionLimit.without_consumer {m : RandomScheme S L} {s : S} {r : PredictionLimit L Q}
    (bad : GenerationOfPredictableNumbersOrIdentifiers m s r) (use : RandomUse S L)
    (unused : ∀ law, m.applied s law → ¬ use.consumes s law) :
    GenerationOfPredictableNumbersOrIdentifiers m s r ∧ ¬ UseOfInsufficientlyRandomValues m s use := by
  refine ⟨bad, ?_⟩
  rintro ⟨law, applied, _, consumed, _⟩
  exact unused law applied consumed

end CWE
