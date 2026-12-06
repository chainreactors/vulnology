import VulnologyExamples.PasswordRequirementExamples

namespace VulnologyTests.Proofs.PasswordRequirementExamples

theorem passwords_length_only_weak : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in WeakPasswordRequirements (model lengthOnly) policy
) :=
CWE.PasswordRequirementExamples.length_only_weak

theorem passwords_no_minimum_weak : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in WeakPasswordRequirements (model (fun _ _ => .accepted)) policy
) :=
CWE.PasswordRequirementExamples.no_minimum_weak

theorem passwords_all_policies_enforced : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in ∀ policy, ¬ WeakPasswordRequirements (model repaired) policy
) :=
CWE.PasswordRequirementExamples.all_policies_enforced

theorem passwords_ineligible_excluded : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in ¬ WeakPasswordRequirements { model lengthOnly with eligible := fun _ password => password ≠ [1, 1] } policy
) :=
CWE.PasswordRequirementExamples.ineligible_password_excluded

theorem passwords_requirements_not_applicable : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in ¬ WeakPasswordRequirements { model lengthOnly with required := fun _ => False } policy
) :=
CWE.PasswordRequirementExamples.requirements_not_applicable

theorem passwords_short_rejected : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in repaired policy [1] = .tooShort
) :=
CWE.PasswordRequirementExamples.short_rejected

theorem passwords_compromised_rejected : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in repaired policy [1, 1] = .compromised
) :=
CWE.PasswordRequirementExamples.compromised_rejected

theorem passwords_approved_accepted : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in repaired policy [1, 2] = .accepted
) :=
CWE.PasswordRequirementExamples.approved_accepted

theorem passwords_rejection_audited : (
open CWE CWE.PasswordRequirementProtocol CWE.PasswordRequirementExamples in ∀ history, (execute policy [1, 1] history).2 = history ++ [⟨2, 2, .compromised⟩]
) :=
CWE.PasswordRequirementExamples.every_rejection_audited

end VulnologyTests.Proofs.PasswordRequirementExamples
