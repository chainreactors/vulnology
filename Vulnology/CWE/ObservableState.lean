import Vulnology.CWE.OutputPredictability

namespace CWE

/-- Both measurements keep the observer, target and background knowledge fixed.
The conditioned reading is available only for a feasible observation of system
or network state. The comparison must rule out gain from identical readings. -/
structure StatePrediction (Law Signal Reading : Type) where
  before : Law → Signal → Prop
  baseline : Law → Option Reading
  conditioned : Law → Signal → Option Reading
  improves : Reading → Reading → Prop
  irrefl : ∀ q, ¬ improves q q

def StatePrediction.attributed (a : StatePrediction L O Q) (signal : O) (enough : Q → Prop) (law : L) :=
  a.before law signal ∧ ∃ q₀ ∈ a.baseline law, ∃ q₁ ∈ a.conditioned law signal,
    a.improves q₀ q₁ ∧ enough q₁

def PredictableFromObservableState (m : RandomScheme S L) (s : S) (a : StatePrediction L O Q)
    (signal : O) (enough : Q → Prop) := m.Failure s (a.attributed signal enough)

def StatePrediction.limit (a : StatePrediction L O Q) (signal : O) (exceeds : Q → Prop) :
    PredictionLimit L Q where
  measured law q := a.before law signal ∧ q ∈ a.conditioned law signal
  exceeds := exceeds

theorem StatePrediction.to_limit {m : RandomScheme S L} {s : S} {a : StatePrediction L O Q}
    {signal : O} {enough exceeds : Q → Prop}
    (bad : PredictableFromObservableState m s a signal enough) (policy : ∀ q, enough q → exceeds q) :
    GenerationOfPredictableNumbersOrIdentifiers m s (a.limit signal exceeds) := by
  obtain ⟨law, applied, available, _, _, q, measured, _, high⟩ := bad
  exact ⟨law, applied, q, ⟨available, measured⟩, policy q high⟩

theorem StatePrediction.unchanged {a : StatePrediction L O Q} {law : L} {signal : O}
    (same : a.conditioned law signal = a.baseline law) (enough : Q → Prop) :
    ¬ a.attributed signal enough law := by
  rintro ⟨_, q₀, base, q₁, conditioned, better, _⟩
  rw [same] at conditioned
  have eq : q₀ = q₁ := Option.some.inj (base.symm.trans conditioned)
  subst q₁
  exact a.irrefl _ better

end CWE
