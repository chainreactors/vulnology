import Vulnology.Mod.MissingParameterPop

namespace VulnologyTests.Proofs.MissingParameterPop

theorem missing_parameter_pop_short : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model fixedCleanup) shortCall
) :=
CWE.MissingParameterPopExamples.short_call

theorem missing_parameter_pop_caller_removed : (
open CWE CWE.MissingParameterPopExamples in (fixedCleanup shortCall).stack = [] ∧ (dynamicCleanup shortCall).stack = [99]
) :=
CWE.MissingParameterPopExamples.caller_data_removed

theorem missing_parameter_pop_variadic : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model fixedCleanup) variadicShort
) :=
CWE.MissingParameterPopExamples.variadic_short_call

theorem missing_parameter_pop_repeated_evidence : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model fixedCleanup) repeatedArgument
) :=
CWE.MissingParameterPopExamples.repeated_argument_still_short

theorem missing_parameter_pop_exhausted : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model fixedCleanup) exhaustedStack
) :=
CWE.MissingParameterPopExamples.exhausted_stack

theorem missing_parameter_pop_exact_call : (
open CWE CWE.MissingParameterPopExamples in ¬ FailureToHandleMissingParameter (model fixedCleanup) exactCall
) :=
CWE.MissingParameterPopExamples.exact_call_safe

theorem missing_parameter_pop_dynamic_all : (
open CWE CWE.MissingParameterPopExamples in ∀ input, ¬ FailureToHandleMissingParameter (model dynamicCleanup) input
) :=
CWE.MissingParameterPopExamples.dynamic_all_safe

theorem missing_parameter_pop_reject_after_pop : (
open CWE CWE.MissingParameterPopExamples in FailureToHandleMissingParameter (model rejectAfterPop) shortCall
) :=
CWE.MissingParameterPopExamples.rejecting_after_pop_unsafe

theorem missing_parameter_pop_no_observation : (
open CWE CWE.MissingParameterPopExamples in ¬ FailureToHandleMissingParameter unobserved shortCall
) :=
CWE.MissingParameterPopExamples.no_observation

theorem missing_parameter_pop_repaired_all : (
open CWE CWE.MissingParameterPopExamples in ∀ input, ¬ FailureToHandleMissingParameter (model repaired) input
) :=
CWE.MissingParameterPopExamples.repaired_all_safe

theorem missing_parameter_pop_missing_alone : (
open CWE CWE.MissingParameterPopExamples in ((model dynamicCleanup).rule shortCall).Missing shortCall.arguments ∧ ¬ FailureToHandleMissingParameter (model dynamicCleanup) shortCall
) :=
CWE.MissingParameterPopExamples.missing_alone_insufficient

theorem missing_parameter_pop_rejection_preserves : (
open CWE CWE.MissingParameterPopExamples in (repaired shortCall).rejected = true ∧ (repaired shortCall).requested = 0 ∧ (repaired shortCall).stack = shortCall.stack
) :=
CWE.MissingParameterPopExamples.rejection_preserves_caller

theorem missing_parameter_pop_lifts_233 : (
open CWE CWE.MissingParameterPopExamples in ImproperParameterHandling (model fixedCleanup).parameters shortCall
) :=
CWE.missingParameterPop_implies_improperParameterHandling CWE.MissingParameterPopExamples.short_call

theorem missing_parameter_pop_lifts_228 : (
open CWE CWE.MissingParameterPopExamples in ImproperSyntacticStructureHandling ((model fixedCleanup).parameters.observed.syntaxHandling (model fixedCleanup).parameters.Defect) shortCall
) :=
CWE.parameterHandling_implies_improperSyntacticStructureHandling (CWE.missingParameterPop_implies_improperParameterHandling CWE.MissingParameterPopExamples.short_call)

theorem missing_parameter_pop_repaired_accepts_exact : (
open CWE CWE.MissingParameterPopExamples in repaired exactCall = fixedCleanup exactCall
) :=
by rfl

theorem missing_parameter_pop_repaired_rejects_short : (
open CWE CWE.MissingParameterPopExamples in (repaired shortCall).rejected = true
) :=
by rfl

theorem case_234_to_233_refinement : (
open CWE in ∀ {Input Wire Meaning : Type} {m : MissingParameterPop Input Wire Meaning} {input} (h : FailureToHandleMissingParameter m input),
  ImproperParameterHandling m.parameters input
) :=
@CWE.missingParameterPop_implies_improperParameterHandling

end VulnologyTests.Proofs.MissingParameterPop
