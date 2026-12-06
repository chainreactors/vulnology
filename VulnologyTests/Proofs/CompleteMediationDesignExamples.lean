import VulnologyExamples.CompleteMediationDesignExamples

namespace VulnologyTests.Proofs.CompleteMediationDesignExamples

theorem case_638_miss_in_review : (
open CWE CWE.SecureDesign CWE.SecureDesign.CompleteMediation CWE.MediationExamples in
NotUsingCompleteMediation (history true none) ∧ underPrinciple (principle id) [false, true]
) :=
CWE.SecureDesign.CompleteMediation.second_access_in_review

theorem case_638_miss_outside_review : (
open CWE CWE.SecureDesign CWE.SecureDesign.CompleteMediation CWE.MediationExamples in
NotUsingCompleteMediation (history true none) ∧ ¬ underPrinciple (principle id) [false]
) :=
CWE.SecureDesign.CompleteMediation.only_first_access_in_review

end VulnologyTests.Proofs.CompleteMediationDesignExamples
