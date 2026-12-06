import VulnologyExamples.HalsteadExamples

namespace VulnologyTests.Proofs.HalsteadExamples

theorem case_1122_count_repeated_and_distinct_occurrences : (
CWE.Halstead.counts CWE.Halstead.Examples.sample = ⟨2, 2, 3, 3⟩
) :=
by decide

theorem case_1122_vocabulary_is_not_length : (
CWE.ExcessiveHalsteadComplexity .length CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 4) ∧ ¬ CWE.ExcessiveHalsteadComplexity .vocabulary CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 4)
) :=
by decide

theorem case_1122_volume_exact_cutoff : (
CWE.ExcessiveHalsteadComplexity .volume CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 11) ∧ ¬ CWE.ExcessiveHalsteadComplexity .volume CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 12)
) :=
by decide

theorem case_1122_volume_with_non_power_vocabulary : (
CWE.ExcessiveHalsteadComplexity .volume CWE.Halstead.Examples.nonPowerVocabulary (CWE.Halstead.Limit.whole 16) ∧ ¬ CWE.ExcessiveHalsteadComplexity .volume CWE.Halstead.Examples.nonPowerVocabulary (CWE.Halstead.Limit.whole 17)
) :=
by decide

theorem case_1122_difficulty_exact_fractional_cutoff : (
CWE.ExcessiveHalsteadComplexity .difficulty CWE.Halstead.Examples.sample ⟨⟨4, 3, by decide⟩⟩ ∧ ¬ CWE.ExcessiveHalsteadComplexity .difficulty CWE.Halstead.Examples.sample ⟨⟨3, 2, by decide⟩⟩
) :=
by decide

theorem case_1122_effort_includes_difficulty_and_volume : (
CWE.ExcessiveHalsteadComplexity .effort CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 17) ∧ ¬ CWE.ExcessiveHalsteadComplexity .effort CWE.Halstead.Examples.sample (CWE.Halstead.Limit.whole 18)
) :=
by decide

theorem case_1122_empty_vocabulary_does_not_produce_volume : (
CWE.Halstead.measure .volume [] = .error .emptyVocabulary
) :=
rfl

theorem case_1122_difficulty_requires_unique_operands : (
CWE.Halstead.measure .difficulty CWE.Halstead.Examples.noOperands = .error .noDistinctOperands
) :=
rfl

theorem case_1122_effort_requires_defined_difficulty : (
CWE.Halstead.measure .effort CWE.Halstead.Examples.noOperands = .error .noDistinctOperands
) :=
rfl

theorem case_1122_empty_length_is_known_zero : (
CWE.CodeComplexityWithinLimit (CWE.Halstead.measure .length) CWE.Halstead.Above [] (CWE.Halstead.Limit.whole (kind := .length) 0)
) :=
by decide

end VulnologyTests.Proofs.HalsteadExamples
