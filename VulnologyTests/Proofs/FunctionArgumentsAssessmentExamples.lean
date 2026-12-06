import VulnologyExamples.FunctionArgumentsAssessmentExamples

namespace VulnologyTests.Proofs.FunctionArgumentsAssessmentExamples

theorem argument_component_actual_count_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.meaning .count countModel () ∧
    Component.allowed .count transfer countEvent.arguments = false
) :=
CWE.FunctionArgumentsAssessmentExamples.actual_count_defect

theorem argument_component_actual_type_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.meaning .types typeModel () ∧
    Component.allowed .types transfer typeEvent.arguments = false
) :=
CWE.FunctionArgumentsAssessmentExamples.actual_type_defect

theorem argument_component_actual_value_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.meaning .values valueModel () ∧
    Component.allowed .values transfer valueEvent.arguments = false
) :=
CWE.FunctionArgumentsAssessmentExamples.actual_value_defect

theorem argument_component_actual_reference_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.meaning .references referenceModel () ∧
    Component.allowed .references transfer referenceEvent.arguments = false
) :=
CWE.FunctionArgumentsAssessmentExamples.actual_reference_defect

theorem argument_component_same_value_retains_reference_defect : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in mirror.value = source.value ∧
    Component.allowed .values transfer referenceEvent.arguments = true ∧
    Component.allowed .references transfer referenceEvent.arguments = false
) :=
CWE.FunctionArgumentsAssessmentExamples.same_value_retains_reference_defect

theorem argument_component_wrong_value_retains_correct_reference : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .values transfer valueEvent.arguments = false ∧
    Component.allowed .references transfer valueEvent.arguments = true
) :=
CWE.FunctionArgumentsAssessmentExamples.wrong_value_retains_correct_reference

theorem argument_component_extra_operand_has_no_invented_formal_constraint : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .count one [source, flag] = false ∧
    Component.allowed .types one [source, flag] = true ∧
    Component.allowed .values one [source, flag] = true ∧
    Component.allowed .references one [source, flag] = true
) :=
CWE.FunctionArgumentsAssessmentExamples.extra_operand_has_no_invented_formal_constraint

theorem argument_component_distinct_type_can_be_compatible : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .types
    ⟨[⟨[.numeric, .boolean], none, none, none⟩], [], none⟩ [flag] = true
) :=
CWE.FunctionArgumentsAssessmentExamples.distinct_type_can_be_compatible

theorem argument_component_omitted_optional_does_not_supply_an_operand : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .count ⟨[sourceSlot], [destinationSlot], none⟩ [source] = true ∧
    Component.allowed .values ⟨[sourceSlot], [destinationSlot], none⟩ [source] = true
) :=
CWE.FunctionArgumentsAssessmentExamples.omitted_optional_does_not_supply_an_operand

theorem argument_component_explicit_variadic_uses_the_tail_constraint : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .count ⟨[sourceSlot], [], some numericSlot⟩ [source, flag] = true ∧
    Component.allowed .types ⟨[sourceSlot], [], some numericSlot⟩ [source, flag] = false
) :=
CWE.FunctionArgumentsAssessmentExamples.explicit_variadic_uses_the_tail_constraint

theorem argument_component_literal_does_not_invent_a_reference : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .references transfer [literal, destination] = true ∧
    referenceAllowed sourceSlot literal.reference = false
) :=
CWE.FunctionArgumentsAssessmentExamples.literal_does_not_invent_a_reference

theorem argument_component_order_defect_does_not_change_sibling_components : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples CWE.FunctionArgumentsAssessmentExamples in Component.allowed .count positional orderEvent.arguments = true ∧
    Component.allowed .types positional orderEvent.arguments = true ∧
    Component.allowed .values positional orderEvent.arguments = true ∧
    Component.allowed .references positional orderEvent.arguments = true
) :=
CWE.FunctionArgumentsAssessmentExamples.order_defect_does_not_change_sibling_components

end VulnologyTests.Proofs.FunctionArgumentsAssessmentExamples
