import VulnologyExamples.CompleteMediationExamples

namespace VulnologyTests.Proofs.CompleteMediationExamples

theorem case_638_reused_check : (
open CWE.MediationExamples in
CWE.NotUsingCompleteMediation (history true none)
) :=
CWE.MediationExamples.missed_second_access

theorem case_638_fresh_checks : (
open CWE.MediationExamples in
¬ CWE.NotUsingCompleteMediation (history true (some ⟨7, 40, true⟩))
) :=
CWE.MediationExamples.all_accesses_checked

theorem case_638_declined_before_use : (
open CWE.MediationExamples in
¬ CWE.NotUsingCompleteMediation (history false none)
) :=
CWE.MediationExamples.declined_before_use

theorem case_638_late_or_unrelated : (
open CWE.MediationExamples in
∀ c : Check, c.timely = false ∨ c.actor ≠ 7 ∨ c.resource ≠ 40 → CWE.NotUsingCompleteMediation (history true (some c))
) :=
CWE.MediationExamples.late_or_unrelated

end VulnologyTests.Proofs.CompleteMediationExamples
