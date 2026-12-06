import VulnologyTests.Assert
import VulnologyExamples.UrlDecodingExamples

namespace VulnologyTests.Rejections.UrlDecodingExamples

-- url-decoding-once-not-double-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in DoubleDecodingOfSameData (model (run once (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  refine ⟨event0,event0,by decide,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> simp [model,DataTransformation.Applied,once_actual]

-- url-decoding-nested-not-double-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in DoubleDecodingOfSameData (model (run nested (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  refine ⟨event0,eventNested1,by decide,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> simp [model,DataTransformation.Applied,nested_actual]

-- url-decoding-fields-not-double-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in DoubleDecodingOfSameData (model (run fields (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  refine ⟨event0,eventField1,by decide,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩ <;> simp [model,DataTransformation.Applied,fields_actual]

-- url-decoding-twice-not-safe-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ¬DoubleDecodingOfSameData (model (run twice (some sources))) 7
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by intro alleged; exact once_no_double 7 alleged

-- url-decoding-unknown-not-empty-overclaim
expect_proof_error
example : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in run [] none = ⟨[],none⟩
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by decide

end VulnologyTests.Rejections.UrlDecodingExamples
