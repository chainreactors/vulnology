import Vulnology.CWE.UrlHandlingRuntime

namespace CWE.UrlHandlingExamples

open UrlByteCodec UrlHandlingRuntime

def escaped : Request := ⟨7, some [37, 54, 49]⟩
def mixed : Request := ⟨8, some [120, 37, 54, 49]⟩
def nested : Request := ⟨9, some [37, 50, 53, 54, 49]⟩
def form : Request := ⟨10, some [37, 54, 49, 43, 98]⟩
def malformed : Request := ⟨11, some [37, 71, 48, 37, 54, 49]⟩

theorem wrong_encoded {dialect operation request bytes}
    (known : request.bytes = some bytes) (isEncoded : encoded bytes = true)
    (wrong : (operation request).outcome ≠ approvedOutcome dialect request.bytes) :
    ImproperHandlingOfUrlEncoding (model dialect operation) request := by
  refine ⟨trivial, ?_, ?_, operation request, rfl, wrong⟩
  · exact ⟨rfl, by change request.bytes.isSome = true; rw [known]; rfl⟩
  · exact ⟨bytes, known, isEncoded⟩

theorem omitted_encoded_input :
    ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) escaped := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem omitted_partially_encoded_input :
    ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) mixed := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem double_changes_url_handling :
    ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.repeated .uriComponent))) nested := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem wrong_form_dialect :
    ImproperHandlingOfUrlEncoding (model .formComponent (evaluate (.single .uriComponent))) form := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem wrong_uri_dialect :
    ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.single .formComponent))) form := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem rejecting_everything_is_not_correct :
    ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .reject)) escaped := by
  exact wrong_encoded rfl (by decide) (by decide)

theorem repeated_unchanged_output_no_177 :
    ¬ ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.repeated .uriComponent))) escaped := by
  apply correctUrlHandling_excludes_177
  intro output actual
  change output = evaluate (.repeated .uriComponent) escaped at actual
  subst output
  change (evaluate (.repeated .uriComponent) escaped).outcome = approvedOutcome .uriComponent escaped.bytes
  decide

theorem plain_omission_no_177 :
    ¬ ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate .omit)) ⟨12,some [97]⟩ := by
  rintro ⟨_, _, encodedInput, _⟩
  rcases encodedInput with ⟨bytes, equality, encoded⟩
  have same : bytes = [97] := Option.some.inj equality.symm
  subst bytes
  contradiction

theorem malformed_rejection_preserves_actual_error :
    (evaluate (.single .uriComponent) malformed).outcome = .error (.codec (.invalidHex 1)) ∧
      (evaluate (.single .uriComponent) malformed).decoding =
        some ⟨[],some (0,.codec (.invalidHex 1))⟩ := by decide

theorem malformed_encoded_input_no_177 :
    encoded [37,71,48,37,54,49] = true ∧
      ¬ImproperHandlingOfUrlEncoding (model .uriComponent (evaluate (.single .uriComponent))) malformed :=
  ⟨by decide, single_correct_no_177 _ _⟩

theorem omitted_performs_no_decoding : (evaluate .omit escaped).decoding = none := rfl

theorem real_decoding_is_recorded :
    ∃ execution, (evaluate (.single .uriComponent) escaped).decoding = some execution ∧
      execution.events.length = 1 ∧ execution.failure = none :=
  ⟨_, rfl, by decide, rfl⟩

theorem empty_is_known : (evaluate (.single .uriComponent) ⟨1,some []⟩).outcome = .value [] := by decide
theorem absent_is_unknown : (evaluate (.single .uriComponent) ⟨1,none⟩).outcome = .error .unknownInput := rfl

theorem invalid_byte_remains_error :
    (evaluate (.single .uriComponent) ⟨1,some [256]⟩).outcome = .error (.codec (.invalidByte 0)) := by decide

theorem history_and_error_remain (history : List Audit) :
    (execute (evaluate (.single .uriComponent)) malformed history).2 =
      history ++ [⟨11,.error (.codec (.invalidHex 1))⟩] := rfl

end CWE.UrlHandlingExamples
