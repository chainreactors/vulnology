import Vulnology.CWE.ObservableState

namespace VulnologyTests.Proofs.ObservableState

theorem case_341_to_340 : (
open CWE in ∀ {S L O Q : Type} {m : RandomScheme S L} {s : S} {a : StatePrediction L O Q} {o : O} {enough exceeds : Q → Prop}, PredictableFromObservableState m s a o enough → (∀ q, enough q → exceeds q) → GenerationOfPredictableNumbersOrIdentifiers m s (a.limit o exceeds)
) :=
@CWE.StatePrediction.to_limit

theorem case_341_unchanged_reading : (
open CWE in ∀ {L O Q : Type} {a : StatePrediction L O Q} {law : L} {o : O}, a.conditioned law o = a.baseline law → ∀ enough, ¬ a.attributed o enough law
) :=
@CWE.StatePrediction.unchanged

end VulnologyTests.Proofs.ObservableState
