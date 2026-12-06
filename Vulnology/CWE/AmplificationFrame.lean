import Vulnology.CWE.ResourceAmplification
import Vulnology.Mod.QuotingSyntax

namespace CWE.QuotingExamples

theorem emitted_symbols (input : List Nat) : (encode input).length = input.length + 2 := by
  simp [encode, NeutralizationExamples.quoted, Nat.add_assoc]

/-- One opening and one closing symbol are charged on each actual call in
the reviewed window, including calls with empty payloads. -/
theorem emitted_window (emit : List Nat → List NeutralizationExamples.Symbol)
    (refines : ∀ xs, emit xs = encode xs) (inputs : List (List Nat)) (work : List Nat → Nat)
    (ceiling : Nat) (joint gated : Prop) :
    AsymmetricResourceConsumption (ResourceExchange.window () () .produced inputs
      (fun xs => (emit xs).length) work ceiling joint gated) ↔
      let count := (inputs.map List.length).sum + 2 * inputs.length
      joint ∧ ceiling < count ∧ (inputs.map work).sum < count ∧ ¬ gated := by
  have total : (inputs.map (fun xs => (emit xs).length)).sum = (inputs.map List.length).sum + 2 * inputs.length := by
    induction inputs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, refines x, emitted_symbols, ih, Nat.mul_succ]
      omega
  rw [ResourceExchange.window_iff, total]

end CWE.QuotingExamples
