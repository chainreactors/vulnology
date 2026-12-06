import VulnologyExamples.ParameterHandlingExamples

namespace VulnologyTests.Proofs.ParameterHandlingExamples

theorem parameter_handling_missing_name : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unchecked []
) :=
CWE.ParameterHandlingExamples.missing_name

theorem parameter_handling_extra_name : (
open CWE CWE.ParameterHandlingExamples in ImproperExtraParameterHandling unchecked extra
) :=
CWE.ParameterHandlingExamples.extra_names

theorem parameter_handling_unsupported_name : (
open CWE CWE.ParameterHandlingExamples in ImproperUndefinedParameterHandling unchecked unknown
) :=
CWE.ParameterHandlingExamples.unsupported_name

theorem parameter_handling_repeated_extra : (
open CWE CWE.ParameterHandlingExamples in ImproperExtraParameterHandling unchecked repeatedExtra
) :=
CWE.ParameterHandlingExamples.duplicate_evidence_does_not_hide_extra

theorem parameter_handling_valid : (
open CWE CWE.ParameterHandlingExamples in ∀ values position, ¬ ImproperParameterHandling unchecked [group 7 position values]
) :=
CWE.ParameterHandlingExamples.supported_name_safe

theorem parameter_handling_missing_value : (
open CWE CWE.ParameterHandlingExamples in ¬ ImproperParameterHandling unchecked missingValue
) :=
CWE.ParameterHandlingExamples.missing_value_not_parameter_failure

theorem parameter_handling_extra_values : (
open CWE CWE.ParameterHandlingExamples in ¬ ImproperParameterHandling unchecked extraValues
) :=
CWE.ParameterHandlingExamples.extra_values_not_parameter_failure

theorem parameter_handling_repeated_position : (
open CWE CWE.ParameterHandlingExamples in ¬ unchecked.Extra repeatedEvidence (parameters repeatedEvidence)
) :=
CWE.ParameterHandlingExamples.repeated_position_not_extra

theorem parameter_handling_unknown_not_extra : (
open CWE CWE.ParameterHandlingExamples in ¬ unchecked.Extra unknown (parameters unknown)
) :=
CWE.ParameterHandlingExamples.unknown_not_extra

theorem parameter_handling_distinct_names : (
open CWE CWE.ParameterHandlingExamples in ¬ twoNames.Extra distinctNames (parameters distinctNames)
) :=
CWE.ParameterHandlingExamples.distinct_names_not_extra

theorem parameter_handling_no_observation : (
open CWE CWE.ParameterHandlingExamples in ¬ ImproperParameterHandling unobserved []
) :=
CWE.ParameterHandlingExamples.no_observation

theorem parameter_handling_rejected : (
open CWE CWE.ParameterHandlingExamples in ∀ input, ¬ ImproperParameterHandling (model (fun _ => none)) input
) :=
CWE.ParameterHandlingExamples.rejected_safe

theorem parameter_handling_repaired_all : (
open CWE CWE.ParameterHandlingExamples in ∀ input, ¬ ImproperParameterHandling (model repaired) input
) :=
CWE.ParameterHandlingExamples.repaired_all_safe

theorem parameter_handling_repaired_accepts_valid : (
open CWE CWE.ParameterHandlingExamples in repaired valid = some [7]
) :=
by rfl

theorem parameter_handling_repaired_rejects_missing : (
open CWE CWE.ParameterHandlingExamples in repaired [] = none
) :=
by rfl

theorem parameter_handling_repaired_rejects_extra : (
open CWE CWE.ParameterHandlingExamples in repaired extra = none
) :=
by rfl

theorem parameter_handling_repaired_rejects_unknown : (
open CWE CWE.ParameterHandlingExamples in repaired unknown = none
) :=
by rfl

theorem parameter_handling_extra_lifts_233 : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unchecked extra
) :=
CWE.extraParameterHandling_implies_improperParameterHandling CWE.ParameterHandlingExamples.extra_names

theorem parameter_handling_unknown_lifts_233 : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unchecked unknown
) :=
CWE.undefinedParameterHandling_implies_improperParameterHandling CWE.ParameterHandlingExamples.unsupported_name

theorem parameter_handling_lifts_228 : (
open CWE CWE.ParameterHandlingExamples in ImproperSyntacticStructureHandling (unchecked.observed.syntaxHandling unchecked.Defect) []
) :=
CWE.parameterHandling_implies_improperSyntacticStructureHandling CWE.ParameterHandlingExamples.missing_name

end VulnologyTests.Proofs.ParameterHandlingExamples
