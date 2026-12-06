import Vulnology.CWE.FunctionArgumentsAssessment
import VulnologyExamples.FunctionArgumentsExamples

namespace CWE.FunctionArgumentsAssessmentExamples

open FunctionArgumentsProtocol FunctionArgumentsExamples

def transfer : Signature := ⟨[sourceSlot, destinationSlot], [], none⟩
def one : Signature := ⟨[numericSlot], [], none⟩
def positional : Signature := ⟨[{ numericSlot with role := some .source },
  { numericSlot with role := some .destination }], [], none⟩

theorem actual_count_defect : Component.meaning .count countModel () ∧
    Component.allowed .count transfer countEvent.arguments = false := ⟨count_wrong, rfl⟩

theorem actual_type_defect : Component.meaning .types typeModel () ∧
    Component.allowed .types transfer typeEvent.arguments = false := ⟨type_wrong, rfl⟩

theorem actual_value_defect : Component.meaning .values valueModel () ∧
    Component.allowed .values transfer valueEvent.arguments = false := ⟨value_wrong, rfl⟩

theorem actual_reference_defect : Component.meaning .references referenceModel () ∧
    Component.allowed .references transfer referenceEvent.arguments = false := ⟨reference_wrong, rfl⟩

theorem same_value_retains_reference_defect : mirror.value = source.value ∧
    Component.allowed .values transfer referenceEvent.arguments = true ∧
    Component.allowed .references transfer referenceEvent.arguments = false := ⟨rfl, rfl, rfl⟩

theorem wrong_value_retains_correct_reference :
    Component.allowed .values transfer valueEvent.arguments = false ∧
    Component.allowed .references transfer valueEvent.arguments = true := ⟨rfl, rfl⟩

theorem extra_operand_has_no_invented_formal_constraint :
    Component.allowed .count one [source, flag] = false ∧
    Component.allowed .types one [source, flag] = true ∧
    Component.allowed .values one [source, flag] = true ∧
    Component.allowed .references one [source, flag] = true := ⟨rfl, rfl, rfl, rfl⟩

theorem distinct_type_can_be_compatible : Component.allowed .types
    ⟨[⟨[.numeric, .boolean], none, none, none⟩], [], none⟩ [flag] = true := rfl

theorem omitted_optional_does_not_supply_an_operand :
    Component.allowed .count ⟨[sourceSlot], [destinationSlot], none⟩ [source] = true ∧
    Component.allowed .values ⟨[sourceSlot], [destinationSlot], none⟩ [source] = true := ⟨rfl, rfl⟩

theorem explicit_variadic_uses_the_tail_constraint :
    Component.allowed .count ⟨[sourceSlot], [], some numericSlot⟩ [source, flag] = true ∧
    Component.allowed .types ⟨[sourceSlot], [], some numericSlot⟩ [source, flag] = false := ⟨rfl, rfl⟩

theorem literal_does_not_invent_a_reference :
    Component.allowed .references transfer [literal, destination] = true ∧
    referenceAllowed sourceSlot literal.reference = false := ⟨rfl, rfl⟩

theorem order_defect_does_not_change_sibling_components :
    Component.allowed .count positional orderEvent.arguments = true ∧
    Component.allowed .types positional orderEvent.arguments = true ∧
    Component.allowed .values positional orderEvent.arguments = true ∧
    Component.allowed .references positional orderEvent.arguments = true := ⟨rfl, rfl, rfl, rfl⟩

end CWE.FunctionArgumentsAssessmentExamples
