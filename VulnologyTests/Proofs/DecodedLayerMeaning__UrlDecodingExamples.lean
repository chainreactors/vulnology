import Vulnology.CWE.DecodedLayerMeaning
import VulnologyExamples.UrlDecodingExamples

namespace VulnologyTests.Proofs.DecodedLayerMeaning__UrlDecodingExamples

theorem case_174_and_172_output_from_the_completed_layer_is_decoded_again : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let execution := run twice (some sources)
  let terminal := fun origin layer dialect => origin = 7 ∧ layer = 0 ∧ dialect = Dialect.uriComponent
  DoubleDecodingOfSameData (model execution) 7 ∧ ImproperEncodingOrDecoding (terminalCoding execution terminal) event1
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  exact ⟨derived_double, repeatedDecoding_changesTerminalMeaning (first := event0) derived_double
    (congrArg Execution.events twice_actual) rfl (by decide) rfl ⟨rfl,rfl,rfl⟩ (by decide)⟩

theorem case_174_independent_second_read_never_consumes_the_terminal_bytes : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let execution := run originalTwice (some sources)
  DoubleDecodingOfSameData (model execution) 7 ∧ ∀ terminal,
    ¬ ImproperEncodingOrDecoding (terminalCoding execution terminal) eventOriginal1
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  refine ⟨original_double, ?_⟩
  rintro _ ⟨⟨_, _, _, impossible, _⟩, _⟩
  cases impossible

theorem case_174_repeat_with_unchanged_terminal_byte_value : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let execution := run twice (some [⟨7,[97]⟩])
  let b : Event := ⟨1,.decoded 0,7,0,.uriComponent,[97],[97]⟩
  DoubleDecodingOfSameData (model execution) 7 ∧ ∀ terminal,
    ¬ ImproperEncodingOrDecoding (terminalCoding execution terminal) b
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  let a : Event := ⟨0,.original 0,7,0,.uriComponent,[97],[97]⟩
  let b : Event := ⟨1,.decoded 0,7,0,.uriComponent,[97],[97]⟩
  have trace : run twice (some [⟨7,[97]⟩]) = ⟨[a,b],none⟩ := by decide
  refine ⟨?_, fun _ => unchangedTerminalBytes_exclude_meaningLoss rfl⟩
  change DoubleDecodingOfSameData (model (run twice (some [⟨7,[97]⟩]))) 7
  rw [trace]
  exact ⟨a,b,by decide,by simp [model],by simp [model],
    by simp [DataTransformation.Applied, model],by simp [DataTransformation.Applied, model],
    rfl,rfl,rfl,rfl⟩

end VulnologyTests.Proofs.DecodedLayerMeaning__UrlDecodingExamples
