import Vulnology.CWE.IntegerSubtractionEvaluation

namespace VulnologyTests.Proofs.IntegerSubtractionEvaluation

theorem subtraction_lower_bound : (
open CWE CWE.IntegerSubtraction in ∀ (s : IntegerSubtraction Nat) request, IntegerUnderflow s request ↔ s.integer.calculation.inScope request ∧ s.integer.exact request < (s.integer.representation request).lower ∧ ∃ v, s.integer.calculation.produced request (some v) ∧ ¬ s.integer.calculation.correct request (some v)
) :=
open CWE CWE.IntegerSubtraction in underflow_iff

theorem subtraction_arbitrary_policy : (
open CWE CWE.IntegerSubtraction in ∀ (range : IntegerRange) left right (approved : Int → Option Int → Prop) used, IntegerUnderflow (wrapping range left right approved used) () ↔ left - right < range.lower ∧ ¬ approved (left - right) (some (range.wrap (left - right)))
) :=
open CWE CWE.IntegerSubtraction in wrapping_iff

theorem subtraction_exact_underflow : (
open CWE CWE.IntegerSubtraction in IntegerUnderflow (wrapping ⟨-128, 127, by decide⟩ (-128) 1 (fun x r => r = some x) false) ()
) :=
open CWE CWE.IntegerSubtraction in by apply (wrapping_iff ..).mpr; decide

theorem subtraction_modular_underflow_excluded : (
open CWE CWE.IntegerSubtraction in ∀ (r : IntegerRange) l a used, ¬ IntegerUnderflow (wrapping r l a (fun x result => result = some (r.wrap x)) used) ()
) :=
open CWE CWE.IntegerSubtraction in by intro r l a used; rw [wrapping_iff]; simp

theorem subtraction_consumed_result : (
open CWE CWE.IntegerSubtraction in ∀ {Request : Type} (s : IntegerSubtraction Request) q, IntegerUnderflow s q → (∀ v, s.integer.calculation.produced q (some v) → ¬ s.integer.calculation.correct q (some v) → ∃ use, s.integer.calculation.consumed q (some v) use) → IncorrectCalculation s.integer.calculation q
) :=
fun {_} _ _ => CWE.IntegerSubtraction.incorrectCalculation_of_underflow

theorem subtraction_unused_result : (
open CWE CWE.IntegerSubtraction in let s := wrapping IntegerRange.unsigned64 0 1 (fun x result => result = some x) false; IntegerUnderflow s () ∧ ¬ IncorrectCalculation s.integer.calculation ()
) :=
open CWE CWE.IntegerSubtraction in by refine ⟨(wrapping_iff ..).mpr (by decide), ?_⟩; rintro ⟨_, _, _, _, _, h, _⟩; cases h

end VulnologyTests.Proofs.IntegerSubtractionEvaluation
