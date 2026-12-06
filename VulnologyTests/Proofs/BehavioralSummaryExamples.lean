import VulnologyExamples.BehavioralSummaryExamples

namespace VulnologyTests.Proofs.BehavioralSummaryExamples

theorem case_1117_partially_observed_is_unknown : (
CWE.BehavioralSummary.Examples.output.review CWE.BehavioralSummary.Examples.sparse = .unknown
) :=
rfl

theorem case_1117_signature_suffices_for_either_channel : (
CWE.BehavioralSummary.Examples.output.review CWE.BehavioralSummary.Examples.signed = .adequate
) :=
rfl

theorem case_1117_inspected_channels_lack_adequate_detail : (
CWE.BehavioralSummary.Examples.output.review CWE.BehavioralSummary.Examples.documented = .insufficient
) :=
rfl

theorem case_1117_one_known_failure_survives_unrelated_unknown : (
CWE.CallableWithInsufficientBehavioralSummary ⟨"format", [CWE.BehavioralSummary.Examples.output, CWE.BehavioralSummary.Examples.effect]⟩ CWE.BehavioralSummary.Examples.sparse
) :=
by decide

theorem case_1117_foreign_callable_does_not_supply_summary : (
¬ CWE.CallableWithInsufficientBehavioralSummary ⟨"other", [CWE.BehavioralSummary.Examples.effect]⟩ CWE.BehavioralSummary.Examples.sparse
) :=
by decide

end VulnologyTests.Proofs.BehavioralSummaryExamples
