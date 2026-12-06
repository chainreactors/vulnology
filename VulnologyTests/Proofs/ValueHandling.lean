import Vulnology.Mod.ValueHandling

namespace VulnologyTests.Proofs.ValueHandling

theorem value_handling_absent : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling unchecked absent
) :=
CWE.ValueHandlingExamples.absent_value

theorem value_handling_empty : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling unchecked empty
) :=
CWE.ValueHandlingExamples.empty_value

theorem value_handling_blank : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling unchecked blank
) :=
CWE.ValueHandlingExamples.blank_value

theorem value_handling_null : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling unchecked nullValue
) :=
CWE.ValueHandlingExamples.null_value

theorem value_handling_extra : (
open CWE CWE.ValueHandlingExamples in ImproperExtraValueHandling unchecked extra
) :=
CWE.ValueHandlingExamples.extra_values

theorem value_handling_unsupported : (
open CWE CWE.ValueHandlingExamples in ImproperUndefinedValueHandling unchecked unsupported
) :=
CWE.ValueHandlingExamples.unsupported_value

theorem value_handling_repeated_extra : (
open CWE CWE.ValueHandlingExamples in ImproperExtraValueHandling unchecked repeatedExtra
) :=
CWE.ValueHandlingExamples.duplicate_evidence_does_not_hide_extra

theorem value_handling_valid : (
open CWE CWE.ValueHandlingExamples in ¬ ImproperValueHandling unchecked valid
) :=
CWE.ValueHandlingExamples.valid_safe

theorem value_handling_repeated_position : (
open CWE CWE.ValueHandlingExamples in ¬ unchecked.Extra repeatedEvidence [repeatedEvidence]
) :=
CWE.ValueHandlingExamples.repeated_position_not_extra

theorem value_handling_optional : (
open CWE CWE.ValueHandlingExamples in ¬ optional.Missing absent [absent]
) :=
CWE.ValueHandlingExamples.optional_value_not_missing

theorem value_handling_no_name : (
open CWE CWE.ValueHandlingExamples in ∀ input, ¬ unchecked.Missing input []
) :=
CWE.ValueHandlingExamples.missing_name_not_missing_value

theorem value_handling_unknown_name : (
open CWE CWE.ValueHandlingExamples in ¬ unchecked.Undefined unknownName [unknownName]
) :=
CWE.ValueHandlingExamples.unknown_name_not_unsupported_value

theorem value_handling_no_observation : (
open CWE CWE.ValueHandlingExamples in ¬ ImproperValueHandling unobserved absent
) :=
CWE.ValueHandlingExamples.no_observation

theorem value_handling_correct_rejection : (
open CWE CWE.ValueHandlingExamples in ∀ input, ¬ ImproperValueHandling (model (fun _ => none)) input
) :=
CWE.ValueHandlingExamples.rejected_safe

theorem value_handling_repaired_all : (
open CWE CWE.ValueHandlingExamples in ∀ input, ¬ ImproperValueHandling (model repaired) input
) :=
CWE.ValueHandlingExamples.repaired_all_safe

theorem value_handling_repaired_accepts_valid : (
open CWE CWE.ValueHandlingExamples in repaired valid = some [4]
) :=
by rfl

theorem value_handling_repaired_rejects_missing : (
open CWE CWE.ValueHandlingExamples in repaired absent = none
) :=
by rfl

theorem value_handling_repaired_rejects_extra : (
open CWE CWE.ValueHandlingExamples in repaired extra = none
) :=
by rfl

theorem value_handling_repaired_rejects_unsupported : (
open CWE CWE.ValueHandlingExamples in repaired unsupported = none
) :=
by rfl

theorem value_handling_missing_lifts_229 : (
open CWE CWE.ValueHandlingExamples in ImproperValueHandling unchecked absent
) :=
CWE.missingValueHandling_implies_improperValueHandling CWE.ValueHandlingExamples.absent_value

theorem value_handling_extra_lifts_229 : (
open CWE CWE.ValueHandlingExamples in ImproperValueHandling unchecked extra
) :=
CWE.extraValueHandling_implies_improperValueHandling CWE.ValueHandlingExamples.extra_values

theorem value_handling_undefined_lifts_229 : (
open CWE CWE.ValueHandlingExamples in ImproperValueHandling unchecked unsupported
) :=
CWE.undefinedValueHandling_implies_improperValueHandling CWE.ValueHandlingExamples.unsupported_value

theorem value_handling_lifts_228 : (
open CWE CWE.ValueHandlingExamples in ImproperSyntacticStructureHandling (unchecked.observed.syntaxHandling unchecked.Defect) extra
) :=
CWE.valueHandling_implies_improperSyntacticStructureHandling (CWE.extraValueHandling_implies_improperValueHandling CWE.ValueHandlingExamples.extra_values)

theorem value_handling_two_required_one : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling twoRequired valid
) :=
CWE.ValueHandlingExamples.two_required_one_supplied

theorem value_handling_two_allowed : (
open CWE CWE.ValueHandlingExamples in ¬ ImproperValueHandling twoRequired extra
) :=
CWE.ValueHandlingExamples.two_values_allowed

theorem value_handling_duplicate_not_second : (
open CWE CWE.ValueHandlingExamples in twoRequired.Missing repeatedEvidence [repeatedEvidence]
) :=
CWE.ValueHandlingExamples.duplicate_not_second_value

theorem case_229_to_228_refinement : (
open CWE in ∀ {Input Wire Meaning Value : Type} {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperValueHandling m input),
  ImproperSyntacticStructureHandling (m.observed.syntaxHandling m.Defect) input
) :=
@CWE.valueHandling_implies_improperSyntacticStructureHandling

theorem case_230_to_229_refinement : (
open CWE in ∀ {Input Wire Meaning Value : Type} {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperMissingValueHandling m input),
  ImproperValueHandling m input
) :=
@CWE.missingValueHandling_implies_improperValueHandling

theorem case_231_to_229_refinement : (
open CWE in ∀ {Input Wire Meaning Value : Type} {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperExtraValueHandling m input),
  ImproperValueHandling m input
) :=
@CWE.extraValueHandling_implies_improperValueHandling

theorem case_232_to_229_refinement : (
open CWE in ∀ {Input Wire Meaning Value : Type} {m : ValueHandling Input Wire Meaning Value} {input} (h : ImproperUndefinedValueHandling m input),
  ImproperValueHandling m input
) :=
@CWE.undefinedValueHandling_implies_improperValueHandling

end VulnologyTests.Proofs.ValueHandling
