import Vulnology.CWE.PasswordHashEffort
import Vulnology.CWE.HashResistance

namespace CWE.PasswordHashWork

/-- The inexpensive test must also attain the required preimage success rate
within the resources of the hash assessment. Per-password test cost alone
does not supply a distribution of inputs or a probability of recovery. -/
theorem preimage_under_budget (m : PasswordHashWork U S W) (h : HashSecurity U S R) (u : U) (s : S)
    (bad : PasswordHashWithInsufficientEffort m u s) (applied : m.generated u s → h.used u s)
    (expected : h.expected u .preimage)
    (recovery : ∀ c, m.offlineTest u s c → m.affordable u c →
      ∃ r, h.withinBudget u r ∧ h.reachesChance u s .preimage r) : UseOfWeakHash h u s := by
  obtain ⟨generated, _, cost, check, cheap⟩ := bad
  exact ⟨applied generated, .preimage, expected, recovery cost check cheap⟩

theorem cheap_test_without_recovery :
    ∃ (m : PasswordHashWork Unit Unit Unit) (h : HashSecurity Unit Unit Unit),
      PasswordHashWithInsufficientEffort m () () ∧ h.used () () ∧ h.expected () .preimage ∧ ¬ UseOfWeakHash h () () := by
  let m : PasswordHashWork Unit Unit Unit := ⟨fun _ _ => True, fun _ => True,
    fun _ _ _ => True, fun _ _ => True⟩
  let h : HashSecurity Unit Unit Unit := ⟨fun _ _ => True, fun _ p => p = .preimage,
    fun _ _ => True, fun _ _ _ _ => False⟩
  exact ⟨m, h, ⟨trivial, trivial, (), trivial, trivial⟩, trivial, rfl,
    HashSecurity.outside_budget (fun _ _ _ chance => chance.elim)⟩

end CWE.PasswordHashWork
