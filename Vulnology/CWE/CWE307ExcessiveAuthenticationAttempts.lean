import Vulnology.CWE.AuthenticationAttempts

/-! CWE-307, Base, Draft. A feasible short window contains more actually
performed failed attempts for the same approved restriction key than permitted.
A blocked request and successful authentication are not failed attempts.
Authentication correctness does not imply attempt restriction, or conversely. -/
namespace CWE

abbrev ImproperAuthenticationAttemptRestriction [DecidableEq Key]
    (m : AuthenticationAttemptRestriction Key) (window : AuthenticationAttemptWindow Key) : Prop :=
  m.inScope window ∧ m.required window ∧ m.feasible window ∧ m.short window ∧ 0 < window.width ∧
    window.budget < window.failedCount m.events

theorem boundedFailures_excludes_improperAuthenticationAttemptRestriction [DecidableEq Key]
    {m : AuthenticationAttemptRestriction Key} {window : AuthenticationAttemptWindow Key}
    (bounded : window.failedCount m.events ≤ window.budget) :
    ¬ ImproperAuthenticationAttemptRestriction m window := by
  rintro ⟨_, _, _, _, _, excessive⟩
  exact Nat.not_lt_of_ge bounded excessive

end CWE
