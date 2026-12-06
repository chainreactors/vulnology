import VulnologyExamples.RegisterForecastExamples

namespace VulnologyTests.Proofs.RegisterForecastExamples

theorem case_1241_without_330 : (
open CWE CWE.PrngRegister CWE.PrngRegister.Examples in forecast colors true ∧ ¬ UseOfInsufficientlyRandomValues (use colors true) () ordinary
) :=
CWE.PrngRegister.Examples.without_security_use

theorem case_1241_inactive : (
open CWE.PrngRegister CWE.PrngRegister.Examples in ¬ forecast colors false
) :=
by decide

theorem case_1241_finite_register_repeat : (
open CWE.PrngRegister in ∀ {S V : Type} (step : S → S) (emit : S → V) (start : S) (states : List S), (∀ s, s ∈ states) → ∃ i j, i < j ∧ j ≤ states.length ∧ ∀ k, emit (stateAt step start (i+k)) = emit (stateAt step start (j+k))
) :=
fun step emit start states complete => CWE.PrngRegister.repeated_outputs step emit start states complete

end VulnologyTests.Proofs.RegisterForecastExamples
