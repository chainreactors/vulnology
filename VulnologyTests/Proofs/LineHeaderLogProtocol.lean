import Vulnology.CWE.LineHeaderLogProtocol

namespace VulnologyTests.Proofs.LineHeaderLogProtocol

theorem line_output_full_audit_all_inputs : (
open CWE CWE.LineHeaderLogProtocol in ∀ input history, (perform input history).1 = evaluate input ∧ (perform input history).2 = history ++ [⟨input.occurrence,summarize (evaluate input)⟩]
) :=
CWE.LineHeaderLogProtocol.complete_result_and_audit

end VulnologyTests.Proofs.LineHeaderLogProtocol
