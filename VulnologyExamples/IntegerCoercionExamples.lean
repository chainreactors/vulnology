import VulnologyExamples.CalculationExamples
import Vulnology.CWE.IntegerCoercionSemantics

namespace CWE.CoercionExamples

open CalculationExamples IntegerEvaluation

local instance (range : IntegerRange) (value : Int) : Decidable (range.Contains value) :=
  inferInstanceAs (Decidable (range.lower ≤ value ∧ value ≤ range.upper))

local instance (primitive : IntegerPrimitive) (value : Int) : Decidable (primitive.highBitSet value) :=
  inferInstanceAs (Decidable (2 ^ (primitive.bits - 1) ≤ primitive.unsignedBits value))

def signedByte : IntegerPrimitive := ⟨8, by decide, .signed⟩
def unsignedByte : IntegerPrimitive := ⟨8, by decide, .unsigned⟩
def signedWord : IntegerPrimitive := ⟨16, by decide, .signed⟩
def unsignedWord : IntegerPrimitive := ⟨16, by decide, .unsigned⟩

abbrev conversion (source target : IntegerPrimitive) (produced : Int → Int → Prop)
    (bounded : ∀ input result, produced input result → target.range.Contains result) :
    PrimitiveConversion Int where
  numeric := {
    calculation := {
      inScope := fun input => source.range.Contains input
      produced := produced
      correct := fun input result => result = input
      consumed := fun _ _ _ => False }
    sourceValue := id
    sourceBits := fun _ => source.bits
    targetBits := fun _ => target.bits
    preservesData := fun input result => result = input }
  sourceType := fun _ => source
  targetType := fun _ => target
  sourceWidth := fun _ => rfl
  targetWidth := fun _ => rfl
  sourceRepresentable := fun _ scope => scope
  targetRepresentable := bounded

abbrev wrapping (source target : IntegerPrimitive) : PrimitiveConversion Int :=
  conversion source target (fun input result => result = target.range.wrap input) (by
    rintro input result rfl
    exact target.range.wrap_in_range input)

abbrev extendingSign (source target : IntegerPrimitive) : PrimitiveConversion Int :=
  conversion source target (fun input result => result = signExtendedValue source target input) (by
    rintro input result rfl
    exact target.range.wrap_in_range _)

abbrev checked (source target : IntegerPrimitive) : PrimitiveConversion Int :=
  conversion source target (fun input result => checkedValue target.range input = some result) (by
    intro input result delivered
    exact (checkedValue_returns_exact_and_in_range delivered).2)

theorem negative_signed_to_unsigned : SignedToUnsignedError (wrapping signedByte unsignedByte) (-1) := by
  exact ⟨⟨by decide, 255, rfl, by decide⟩, rfl, rfl, by decide⟩

theorem large_unsigned_to_signed : UnsignedToSignedError (wrapping unsignedByte signedByte) 255 := by
  exact ⟨⟨by decide, -1, rfl, by decide⟩, rfl, rfl, by decide⟩

theorem signed_conversion_attribution : IntegerCoercionError (wrapping signedByte unsignedByte) (-1) :=
  signedToUnsigned_implies_integerCoercion negative_signed_to_unsigned

theorem unsigned_conversion_attribution : IntegerCoercionError (wrapping unsignedByte signedByte) 255 :=
  unsignedToSigned_implies_integerCoercion large_unsigned_to_signed

theorem fitting_values_are_preserved (source target : IntegerPrimitive) (input : Int)
    (fits : target.range.Contains input) : ¬ IntegerCoercionError (wrapping source target) input := by
  rintro ⟨_, result, produced, wrong⟩
  have equal : result = target.range.wrap input := produced
  exact wrong (equal.trans (target.range.wrap_eq_self input fits))

theorem positive_signed_value_is_not_a_signedness_error :
    ¬ SignedToUnsignedError (wrapping signedByte unsignedByte) 7 :=
  fun h => fitting_values_are_preserved _ _ _ (by decide) h.1

theorem small_unsigned_value_is_not_a_signedness_error :
    ¬ UnsignedToSignedError (wrapping unsignedByte signedByte) 7 :=
  fun h => fitting_values_are_preserved _ _ _ (by decide) h.1

theorem impossible_source_is_outside_scope :
    ¬ SignedToUnsignedError (wrapping signedByte unsignedByte) (-129) := by
  intro h
  exact (by decide : ¬ signedByte.range.Contains (-129)) h.1.1

abbrev intentionalModulo : PrimitiveConversion Int :=
  { wrapping signedByte unsignedByte with numeric := {
      (wrapping signedByte unsignedByte).numeric with calculation := {
        (wrapping signedByte unsignedByte).numeric.calculation with
        correct := fun input result => result = unsignedByte.range.wrap input } } }

theorem approved_modular_cast_is_not_an_error (input : Int) :
    ¬ SignedToUnsignedError intentionalModulo input := by
  rintro ⟨⟨_, result, produced, wrong⟩, _⟩
  exact wrong produced

private theorem extended_unsigned_to_signed : signExtendedValue unsignedByte signedWord 128 = -128 := by
  simp [signExtendedValue, unsignedByte, signedWord, IntegerPrimitive.unsignedBits,
    IntegerPrimitive.modulus, IntegerPrimitive.range, IntegerRange.wrap]

private theorem extended_signed_to_signed : signExtendedValue signedByte signedWord (-128) = -128 := by
  simp [signExtendedValue, signedByte, signedWord, IntegerPrimitive.unsignedBits,
    IntegerPrimitive.modulus, IntegerPrimitive.range, IntegerRange.wrap]

theorem sign_extension_into_signed_is_unexpected :
    UnexpectedSignExtension (extendingSign unsignedByte signedWord) 128 := by
  exact ⟨by decide, by decide, by decide, -128,
    extended_unsigned_to_signed.symm, extended_unsigned_to_signed.symm, by decide⟩

theorem sign_extension_into_unsigned_is_unexpected :
    UnexpectedSignExtension (extendingSign unsignedByte unsignedWord) 128 := by
  exact ⟨by decide, by decide, by decide, 65408, rfl, rfl, by decide⟩

theorem sign_extension_attribution : IntegerCoercionError (extendingSign unsignedByte signedWord) 128 :=
  unexpectedSignExtension_implies_integerCoercion sign_extension_into_signed_is_unexpected

theorem correct_signed_widening_is_not_an_error :
    ¬ UnexpectedSignExtension (extendingSign signedByte signedWord) (-128) := by
  rintro ⟨_, _, _, result, produced, _, wrong⟩
  have actual : result = signExtendedValue signedByte signedWord (-128) := produced
  have equal : result = -128 := actual.trans extended_signed_to_signed
  exact wrong equal

abbrev otherWidening : PrimitiveConversion Int :=
  conversion unsignedByte signedWord
    (fun input result => result = signedWord.range.wrap (input + 1)) (by
      rintro input result rfl
      exact signedWord.range.wrap_in_range _)

theorem other_widening_error_is_not_sign_extension :
    IntegerCoercionError otherWidening 128 ∧ ¬ UnexpectedSignExtension otherWidening 128 := by
  refine ⟨⟨by decide, 129, rfl, by decide⟩, ?_⟩
  rintro ⟨_, _, _, result, produced, extended, _⟩
  have actual : result = 129 := produced
  have signValue : result = signExtendedValue unsignedByte signedWord 128 := extended
  have signExtended : result = -128 := signValue.trans extended_unsigned_to_signed
  omega

theorem signedness_error_can_also_truncate :
    SignedToUnsignedError (wrapping signedWord unsignedByte) (-1) ∧
      NumericTruncation (wrapping signedWord unsignedByte).numeric (-1) := by
  exact ⟨⟨⟨by decide, 255, rfl, by decide⟩, rfl, rfl, by decide⟩,
    by decide, by decide, 255, rfl, by decide, by decide⟩

theorem sign_extension_is_not_narrowing :
    ¬ NumericTruncation (extendingSign unsignedByte signedWord).numeric 128 := by
  rintro ⟨_, impossible, _⟩
  exact (by decide : ¬ (16 < 8)) impossible

theorem checked_all_inputs_correct (source target : IntegerPrimitive) (input : Int) :
    ¬ IntegerCoercionError (checked source target) input := by
  rintro ⟨_, result, delivered, wrong⟩
  exact wrong (checkedValue_returns_exact_and_in_range delivered).1

theorem checked_all_inputs_exclude_signedness (source target : IntegerPrimitive) (input : Int) :
    ¬ SignedToUnsignedError (checked source target) input ∧
      ¬ UnsignedToSignedError (checked source target) input ∧
        ¬ UnexpectedSignExtension (checked source target) input :=
  ⟨fun h => checked_all_inputs_correct source target input h.1,
    fun h => checked_all_inputs_correct source target input h.1,
    fun h => checked_all_inputs_correct source target input
      (unexpectedSignExtension_implies_integerCoercion h)⟩

end CWE.CoercionExamples
