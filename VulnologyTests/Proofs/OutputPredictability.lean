import Vulnology.CWE.OutputPredictability

namespace VulnologyTests.Proofs.OutputPredictability

theorem case_340_to_330 : (
open CWE in ∀ {S L Q : Type} {m : RandomScheme S L} {s : S} {r : PredictionLimit L Q} {use : RandomUse S L}, GenerationOfPredictableNumbersOrIdentifiers m s r → use.relies s → (∀ l, m.applied s l → r.shortfall l → use.consumes s l ∧ ¬ use.adequate s l) → UseOfInsufficientlyRandomValues m s use
) :=
@CWE.PredictionLimit.to_security_use

theorem case_340_no_consumer : (
open CWE in ∀ {S L Q : Type} {m : RandomScheme S L} {s : S} {r : PredictionLimit L Q} , GenerationOfPredictableNumbersOrIdentifiers m s r → ∀ use : RandomUse S L, (∀ l, m.applied s l → ¬ use.consumes s l) → GenerationOfPredictableNumbersOrIdentifiers m s r ∧ ¬ UseOfInsufficientlyRandomValues m s use
) :=
@CWE.PredictionLimit.without_consumer

end VulnologyTests.Proofs.OutputPredictability
