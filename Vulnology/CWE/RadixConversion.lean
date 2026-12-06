import Vulnology.CWE.RadixParsing
import Vulnology.CWE.TypeConversionModel

namespace CWE.Radix

inductive ConversionType where | numeral | quantity
  deriving DecidableEq

/-- An independently approved value conversion for the same input and parse.
An application that requires an exact radix can disagree about handling even
when the result of the conversion meets this value-only contract. -/
def Parser.conversion (p : Parser I V) : TypeConversion I I (Option V) ConversionType where
  inScope := p.numericInput
  source := id
  sourceType _ := .numeral
  targetType _ := .quantity
  executes request input fromType toType result :=
    input = request ∧ fromType = .numeral ∧ toType = .quantity ∧ result = p.outcome input (p.selected input)
  contract request input fromType toType result :=
    input = request ∧ fromType = .numeral ∧ toType = .quantity ∧ result = p.outcome input (p.required input)
  consumed _ _ _ := False

theorem conversion_iff (p : Parser I V) (i : I) : IncorrectTypeConversion p.conversion i ↔
    p.numericInput i ∧ p.outcome i (p.selected i) ≠ p.outcome i (p.required i) := by
  simp [IncorrectTypeConversion, Parser.conversion, TypeConversion.calculation]

theorem numeric_disagreement_implies_704 (p : Parser I V) (i : I)
    (agreement : p.agreement i = .numericOutcome) (bad : IncorrectParsingOfNumbersWithDifferentRadices p i) :
    IncorrectTypeConversion p.conversion i := by
  apply (conversion_iff p i).mpr
  exact ⟨bad.1, by simpa [Parser.accountsFor, agreement] using bad.2.2.2⟩

/-- The one-digit numeral seven denotes seven in both bases. -/
theorem different_radix_same_value : ∃ (p : Parser Unit Nat),
    IncorrectParsingOfNumbersWithDifferentRadices p () ∧ ¬ IncorrectTypeConversion p.conversion () := by
  let p : Parser Unit Nat := ⟨fun _ => True, fun _ => True, fun _ => ⟨8, by decide⟩,
    fun _ => .digits ⟨10, by decide⟩, fun _ => .digits ⟨8, by decide⟩,
    fun _ => .requiredRadix, fun _ _ => some 7⟩
  refine ⟨p, ⟨trivial, trivial, Or.inl (by decide), ?_⟩, ?_⟩
  · change Handling.digits ⟨10, by decide⟩ ≠ Handling.digits ⟨8, by decide⟩; decide
  · rw [conversion_iff]; simp [p, Parser.outcome]

end CWE.Radix
