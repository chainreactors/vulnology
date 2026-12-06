import VulnologyExamples.LayoutUseExamples

namespace VulnologyTests.Proofs.LayoutUseExamples

theorem case_188_field_offset : (
open CWE in RelianceOnDataMemoryLayout LayoutExamples.field
) :=
CWE.LayoutExamples.wrong_offset

theorem case_188_reader_already_incorrect : (
open CWE in RelianceOnDataMemoryLayout LayoutExamples.field ∧ ¬ ImproperInteraction LayoutExamples.separate ()
) :=
CWE.LayoutExamples.reader_already_incorrect

theorem case_188_private_error : (
open CWE in RelianceOnDataMemoryLayout LayoutExamples.field ∧ ¬ InsufficientEncapsulationOfMachineDependentFunctionality LayoutExamples.internal
) :=
CWE.LayoutExamples.internal_error

end VulnologyTests.Proofs.LayoutUseExamples
