import Vulnology.Core.Verify
import Vulnology.CWE.CWE190IntegerOverflow
import Vulnology.CWE.CWE191IntegerUnderflow

namespace Vulnology.Adapters.Numeric

open CWE Vulnology.Core

/-- Typed evidence for an integer arithmetic calculation with representable bounds `[lower, upper]`. -/
structure NumericEvidence where
  inScope : Bool
  lower : Int
  upper : Int
  left : Int
  right : Int
  exact : Int
  produced : Option Int
  approvedResult : Bool
  consumedForSecurity : Bool
  deriving DecidableEq, Repr

private def safeRange (e : NumericEvidence) : IntegerRange :=
  if h : e.lower ≤ e.upper then ⟨e.lower, e.upper, h⟩
  else ⟨e.lower, e.lower, Int.le_refl e.lower⟩

private theorem safeRange_eq {e : NumericEvidence} (h : e.lower ≤ e.upper) :
    safeRange e = ⟨e.lower, e.upper, h⟩ := dif_pos h

private def inRange (e : NumericEvidence) (v : Int) : Bool :=
  decide (e.lower ≤ v ∧ v ≤ e.upper)

/-- Construct the formal `IntegerCalculation` model.
    A produced integer value is admitted only when representable within `[lower, upper]` (and `lower ≤ upper`). -/
def NumericEvidence.toIntCalc (e : NumericEvidence) : IntegerCalculation Unit where
  calculation := {
    inScope := fun _ => e.inScope = true ∧ e.lower ≤ e.upper
    produced := fun _ res =>
      match res with
      | none => e.produced = none
      | some v => e.produced = some v ∧ (safeRange e).Contains v
    correct := fun _ _ => e.approvedResult = true
    consumed := fun _ _ use => e.consumedForSecurity = true ∧ use = .securityDecision
  }
  representation := fun _ => safeRange e
  exact := fun _ => e.exact
  producedRepresentable := fun _ _ h => h.2

/-- Construct the formal `IntegerSubtraction` model (`exact := left - right`). -/
def NumericEvidence.toIntSub (e : NumericEvidence) : IntegerSubtraction Unit where
  integer := {
    calculation := {
      inScope := fun _ => e.inScope = true ∧ e.lower ≤ e.upper
      produced := fun _ res =>
        match res with
        | none => e.produced = none
        | some v => e.produced = some v ∧ (safeRange e).Contains v
      correct := fun _ _ => e.approvedResult = true
      consumed := fun _ _ use => e.consumedForSecurity = true ∧ use = .securityDecision
    }
    representation := fun _ => safeRange e
    exact := fun _ => e.left - e.right
    producedRepresentable := fun _ _ h => h.2
  }
  left := fun _ => e.left
  right := fun _ => e.right
  exactSubtraction := fun _ => rfl

/-- CWE-190: Integer Overflow or Wraparound. -/
def checkIntegerOverflow (e : NumericEvidence) : Bool :=
  e.inScope && decide (e.lower ≤ e.upper) && decide (e.upper < e.exact) && !e.approvedResult &&
    match e.produced with
    | none => true
    | some v => inRange e v

theorem checkIntegerOverflow_sound (e : NumericEvidence) :
    checkIntegerOverflow e = true ↔ IntegerOverflow e.toIntCalc () := by
  unfold checkIntegerOverflow IntegerOverflow NumericEvidence.toIntCalc
  dsimp only
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hScope, hOrd⟩, hGt⟩, hApp⟩, hProd⟩
    have hSr := safeRange_eq hOrd
    refine ⟨⟨hScope, hOrd⟩, ?_, ?_⟩
    · simpa [hSr] using hGt
    · cases hp : e.produced with
      | none =>
        exact ⟨none, rfl, by simp [hApp]⟩
      | some v =>
        rw [hp] at hProd
        unfold inRange at hProd
        rw [decide_eq_true_eq] at hProd
        exact ⟨some v, ⟨rfl, by simpa [hSr, IntegerRange.Contains] using hProd⟩, by simp [hApp]⟩
  · rintro ⟨⟨hScope, hOrd⟩, hGt, res, hP, hWrong⟩
    have hSr := safeRange_eq hOrd
    rw [hSr] at hGt
    have hApp : e.approvedResult = false := by
      cases ha : e.approvedResult
      · rfl
      · exact False.elim (hWrong ha)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨⟨⟨hScope, hOrd⟩, hGt⟩, hApp⟩, ?_⟩
    cases res with
    | none =>
      rw [hP]
    | some v =>
      rcases hP with ⟨hp, hC⟩
      rw [hp]
      unfold inRange
      rw [decide_eq_true_eq]
      simpa [hSr, IntegerRange.Contains] using hC

instance : DecidableWeakness NumericEvidence (fun e => IntegerOverflow e.toIntCalc ()) where
  check := checkIntegerOverflow
  sound := checkIntegerOverflow_sound

/-- CWE-191: Integer Underflow (Wrap or Wraparound). -/
def checkIntegerUnderflow (e : NumericEvidence) : Bool :=
  e.inScope && decide (e.lower ≤ e.upper) && decide (e.left - e.right < e.lower) && !e.approvedResult &&
    match e.produced with
    | none => false
    | some v => inRange e v && decide (v ≠ e.left - e.right)

theorem checkIntegerUnderflow_sound (e : NumericEvidence) :
    checkIntegerUnderflow e = true ↔ IntegerUnderflow e.toIntSub () := by
  unfold checkIntegerUnderflow IntegerUnderflow NumericEvidence.toIntSub
  dsimp only
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hScope, hOrd⟩, hLt⟩, hApp⟩, hProd⟩
    have hSr := safeRange_eq hOrd
    refine ⟨⟨hScope, hOrd⟩, ?_, ?_⟩
    · simpa [hSr] using hLt
    · cases hp : e.produced with
      | none =>
        rw [hp] at hProd
        cases hProd
      | some v =>
        rw [hp] at hProd
        simp only [Bool.and_eq_true, inRange, decide_eq_true_eq] at hProd
        exact ⟨v, ⟨rfl, by simpa [hSr, IntegerRange.Contains] using hProd.1⟩, hProd.2, by simp [hApp]⟩
  · rintro ⟨⟨hScope, hOrd⟩, hLt, v, ⟨hp, hC⟩, hNe, hWrong⟩
    have hSr := safeRange_eq hOrd
    rw [hSr] at hLt
    have hApp : e.approvedResult = false := by
      cases ha : e.approvedResult
      · rfl
      · exact False.elim (hWrong ha)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨⟨⟨hScope, hOrd⟩, hLt⟩, hApp⟩, ?_⟩
    rw [hp]
    simp only [Bool.and_eq_true, inRange, decide_eq_true_eq]
    exact ⟨by simpa [hSr, IntegerRange.Contains] using hC, hNe⟩

instance : DecidableWeakness NumericEvidence (fun e => IntegerUnderflow e.toIntSub ()) where
  check := checkIntegerUnderflow
  sound := checkIntegerUnderflow_sound

/-- Explicit parent lift: CWE-190 -> CWE-682 (requires the incorrect result to be consumed). -/
theorem lift_190_to_682 {e : NumericEvidence} (h : IntegerOverflow e.toIntCalc ())
    (hUsed : e.consumedForSecurity = true) :
    IncorrectCalculation e.toIntCalc.calculation () :=
  integerOverflow_implies_incorrectCalculation h (fun _ _ => ⟨.securityDecision, hUsed, rfl⟩)

/-- Explicit parent lift: CWE-191 -> CWE-682 (requires the incorrect result to be consumed). -/
theorem lift_191_to_682 {e : NumericEvidence} (h : IntegerUnderflow e.toIntSub ())
    (hUsed : e.consumedForSecurity = true) :
    IncorrectCalculation e.toIntSub.integer.calculation () := by
  rcases h.2.2 with ⟨result, produced, _, wrong⟩
  exact ⟨h.1, some result, .securityDecision, produced, wrong, ⟨hUsed, rfl⟩⟩

end Vulnology.Adapters.Numeric
