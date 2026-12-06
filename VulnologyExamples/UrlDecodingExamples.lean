import Vulnology.CWE.UrlDecodingRuntime

namespace CWE.UrlDecodingExamples

open UrlByteCodec UrlDecodingRuntime

def encoded : List Nat := [37, 50, 53, 54, 49]
def intermediate : List Nat := [37, 54, 49]
def sources : List Source := [⟨7, encoded⟩, ⟨8, encoded⟩]
def first : Command := ⟨.original 0, 0, some .uriComponent⟩
def second : Command := ⟨.decoded 0, 0, some .uriComponent⟩
def nestedSecond : Command := ⟨.decoded 0, 1, some .uriComponent⟩
def otherField : Command := ⟨.original 1, 0, some .uriComponent⟩
def once : List Command := [first]
def twice : List Command := [first, second]
def originalTwice : List Command := [first, first]
def nested : List Command := [first, nestedSecond]
def fields : List Command := [first, otherField]
def event0 : Event := ⟨0, .original 0, 7, 0, .uriComponent, encoded, intermediate⟩
def event1 : Event := ⟨1, .decoded 0, 7, 0, .uriComponent, intermediate, [97]⟩
def eventOriginal1 : Event := ⟨1, .original 0, 7, 0, .uriComponent, encoded, intermediate⟩
def eventNested1 : Event := ⟨1, .decoded 0, 7, 1, .uriComponent, intermediate, [97]⟩
def eventField1 : Event := ⟨1, .original 1, 8, 0, .uriComponent, encoded, intermediate⟩

theorem once_actual : run once (some sources) = ⟨[event0], none⟩ := by decide
theorem twice_actual : run twice (some sources) = ⟨[event0, event1], none⟩ := by decide
theorem original_twice_actual : run originalTwice (some sources) = ⟨[event0, eventOriginal1], none⟩ := by decide
theorem nested_actual : run nested (some sources) = ⟨[event0, eventNested1], none⟩ := by decide
theorem fields_actual : run fields (some sources) = ⟨[event0, eventField1], none⟩ := by decide

theorem derived_double : DoubleDecodingOfSameData (model (run twice (some sources))) 7 := by
  rw [twice_actual]
  exact ⟨event0, event1, by decide, by simp [model], by simp [model],
    by simp [DataTransformation.Applied, model], by simp [DataTransformation.Applied, model],
    rfl, rfl, rfl, rfl⟩

theorem original_double : DoubleDecodingOfSameData (model (run originalTwice (some sources))) 7 := by
  rw [original_twice_actual]
  exact ⟨event0, eventOriginal1, by decide, by simp [model], by simp [model],
    by simp [DataTransformation.Applied, model], by simp [DataTransformation.Applied, model],
    rfl, rfl, rfl, rfl⟩

theorem original_double_does_not_require_changed_output :
    event0.output = eventOriginal1.output ∧
      DoubleDecodingOfSameData (model (run originalTwice (some sources))) 7 :=
  ⟨rfl, original_double⟩

theorem once_no_double (origin) : ¬ DoubleDecodingOfSameData (model (run once (some sources))) origin := by
  rw [once_actual]
  apply uniqueLayerDecoding_excludes_174
  intro a b scopedA scopedB _ _ _ _ _ _
  simp only [model, List.mem_singleton] at scopedA scopedB
  exact scopedA.trans scopedB.symm

theorem nested_no_double (origin) : ¬ DoubleDecodingOfSameData (model (run nested (some sources))) origin := by
  rw [nested_actual]
  apply uniqueLayerDecoding_excludes_174
  intro a b scopedA scopedB _ _ _ _ layer _
  simp only [model, List.mem_cons, List.not_mem_nil, or_false] at scopedA scopedB
  rcases scopedA with rfl | rfl <;> rcases scopedB with rfl | rfl
  · rfl
  · cases layer
  · cases layer
  · rfl

theorem separate_fields_no_double (origin) : ¬ DoubleDecodingOfSameData (model (run fields (some sources))) origin := by
  rw [fields_actual]
  apply uniqueLayerDecoding_excludes_174
  intro a b scopedA scopedB _ _ originA originB _ _
  simp only [model, List.mem_cons, List.not_mem_nil, or_false] at scopedA scopedB
  rcases scopedA with rfl | rfl <;> rcases scopedB with rfl | rfl
  · rfl
  · have impossible : (7 : Nat) = 8 := originA.trans originB.symm; contradiction
  · have impossible : (8 : Nat) = 7 := originA.trans originB.symm; contradiction
  · rfl

theorem identical_bytes_are_not_origin_identity : sources[0]?.map Source.bytes = sources[1]?.map Source.bytes ∧
    sources[0]?.map Source.origin ≠ sources[1]?.map Source.origin := by decide

theorem empty_known_is_not_unknown : run [] (some []) = ⟨[], none⟩ ∧
    run [] none = ⟨[], some (0, .unknownSources)⟩ := by decide

theorem invalid_reference_retains_prefix :
    run [first, ⟨.decoded 2, 0, some .uriComponent⟩, second] (some sources) =
      ⟨[event0], some (1, .missingDecoded 2)⟩ := by decide

theorem unknown_dialect_retains_prefix :
    run [first, ⟨.decoded 0, 0, none⟩, second] (some sources) =
      ⟨[event0], some (1, .codec .unknownDialect)⟩ := by decide

theorem missing_original_is_explicit : run [⟨.original 4, 0, some .uriComponent⟩] (some sources) =
    ⟨[], some (0, .missingOriginal 4)⟩ := by decide

theorem codec_error_stops_before_later_commands :
    run [first, second] (some [⟨7, [37, 71, 48]⟩]) = ⟨[], some (0, .codec (.invalidHex 1))⟩ := by decide

theorem no_transformation_from_failed_calls :
    ¬ DoubleDecodingOfSameData
      (model (run [first, second] (some [⟨7, [37, 71, 48]⟩]))) 7 := by
  rw [codec_error_stops_before_later_commands]
  rintro ⟨a, b, _, member, _⟩
  simp [model] at member

theorem prior_audit_and_error_remain (history : List Audit) :
    (execute (run [⟨.original 4, 0, some .uriComponent⟩]) 91 (some sources) history).2 =
      history ++ [⟨91, ⟨0, some (0, .missingOriginal 4)⟩⟩] := rfl

theorem report_free_actual_sources :
    event1.source = .decoded 0 ∧ event1.input = event0.output ∧ event1.origin = event0.origin := by decide

end CWE.UrlDecodingExamples
