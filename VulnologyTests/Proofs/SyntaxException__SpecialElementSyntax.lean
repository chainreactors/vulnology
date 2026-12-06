import Vulnology.CWE.SyntaxException
import Vulnology.Mod.SpecialElementSyntax

namespace VulnologyTests.Proofs.SyntaxException__SpecialElementSyntax

theorem case_228_and_703_two_records_violate_the_exceptional_input_policy : (
open CWE CWE.NeutralizationExamples CWE.SyntaxHandlingExamples in let s := CWE.SyntaxHandlingExamples.model raw 1
  ImproperSyntacticStructureHandling s [7, 0, 8] ∧
    ImproperExceptionalConditionManagement (s.management (fun i w => ¬ s.wellFormed i w) (fun _ _ => True)) [7, 0, 8]
) :=
open CWE CWE.NeutralizationExamples CWE.SyntaxHandlingExamples in ⟨invalid_records, SyntaxHandling.improperSyntax_implies_exceptionalManagementFailure invalid_records
    (fun _ _ malformed => malformed)⟩

theorem case_228_routine_malformed_input_outside_the_exception_policy : (
open CWE CWE.NeutralizationExamples CWE.SyntaxHandlingExamples in let s := CWE.SyntaxHandlingExamples.model raw 1
  ImproperSyntacticStructureHandling s [7, 0, 8] ∧
    ¬ ImproperExceptionalConditionManagement (s.management (fun _ _ => False) (fun _ _ => True)) [7, 0, 8]
) :=
open CWE CWE.NeutralizationExamples CWE.SyntaxHandlingExamples in by
  refine ⟨invalid_records, ?_⟩
  rintro ⟨_, _, _, unusual, _⟩
  exact unusual

end VulnologyTests.Proofs.SyntaxException__SpecialElementSyntax
