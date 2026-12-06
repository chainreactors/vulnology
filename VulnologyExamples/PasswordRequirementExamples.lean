import Vulnology.CWE.PasswordRequirementModel
import Vulnology.CWE.PasswordRequirementProtocol

namespace CWE.PasswordRequirementExamples

open PasswordRequirementProtocol

abbrev policy : Policy := ⟨2, [[1, 1]]⟩

theorem length_only_weak : WeakPasswordRequirements (model lengthOnly) policy :=
  ⟨trivial, trivial, trivial, [1, 1], trivial, rfl, by simp [model, Strong, policy]⟩

theorem no_minimum_weak : WeakPasswordRequirements (model (fun _ _ => .accepted)) policy :=
  ⟨trivial, trivial, trivial, [], trivial, rfl, by simp [model, Strong, policy]⟩

theorem all_policies_enforced (policy) : ¬ WeakPasswordRequirements (model repaired) policy := repaired_excludes policy

theorem ineligible_password_excluded : ¬ WeakPasswordRequirements
    { model lengthOnly with eligible := fun _ password => password ≠ [1, 1] } policy := by
  rintro ⟨_, _, _, password, eligible, accepted, weak⟩
  change (lengthOnly policy password == Result.accepted) = true at accepted
  have length : 2 ≤ password.length := by
    unfold lengthOnly at accepted
    split at accepted
    · assumption
    · contradiction
  have leaked : password ∈ [[1, 1]] := by
    apply Classical.byContradiction
    intro absent
    exact weak ⟨length, absent⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at leaked
  exact eligible leaked

theorem requirements_not_applicable :
    ¬ WeakPasswordRequirements { model lengthOnly with required := fun _ => False } policy := by
  rintro ⟨_, _, impossible, _⟩
  exact impossible

theorem short_rejected : repaired policy [1] = .tooShort := rfl
theorem compromised_rejected : repaired policy [1, 1] = .compromised := rfl
theorem approved_accepted : repaired policy [1, 2] = .accepted := rfl
theorem every_rejection_audited (history) :
    (execute policy [1, 1] history).2 = history ++ [⟨2, 2, .compromised⟩] := rfl

end CWE.PasswordRequirementExamples
