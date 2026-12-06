namespace CWE

/-- One use of a configured scheme. Work may represent any resource model.
An offline test must actually distinguish candidate passwords against this record. -/
structure PasswordHashWork (Use Scheme Work : Type) where
  generated : Use → Scheme → Prop
  passwordInput : Use → Prop
  offlineTest : Use → Scheme → Work → Prop
  affordable : Use → Work → Prop

/-- CWE-916. The cost of an available offline test falls below the protection
required for this password and its operating environment. -/
def PasswordHashWithInsufficientEffort (m : PasswordHashWork U S W) (u : U) (s : S) : Prop :=
  m.generated u s ∧ m.passwordInput u ∧ ∃ cost, m.offlineTest u s cost ∧ m.affordable u cost

namespace PasswordHashWork

/-- A concrete test with a reviewed upper bound suffices for a positive finding.
A lower bound must cover every available test to establish adequate effort. -/
inductive Finding where
  | noGeneration | otherInput
  | cheap (upper minimum : Nat) (below : upper < minimum)
  | sufficient (lower minimum : Nat) (enough : minimum ≤ lower)

def Finding.indicates : Finding → Bool
  | .cheap .. => true
  | _ => false

/-- Interpretation of a reviewed work bound on this exact use of the scheme.
The numeric adapter admits units with a strict affordability threshold. -/
def Finding.supported (m : PasswordHashWork U S Nat) (u : U) (s : S) : Finding → Prop
  | .noGeneration => ¬ m.generated u s
  | .otherInput => ¬ m.passwordInput u
  | .cheap upper minimum _ => m.generated u s ∧ m.passwordInput u ∧
      (∃ cost, m.offlineTest u s cost ∧ cost ≤ upper) ∧ (∀ cost, cost < minimum → m.affordable u cost)
  | .sufficient lower minimum _ =>
      (∀ cost, m.offlineTest u s cost → lower ≤ cost) ∧ (∀ cost, m.affordable u cost → cost < minimum)

theorem Finding.sound (f : Finding) (m : PasswordHashWork U S Nat) (u : U) (s : S)
    (support : f.supported m u s) : f.indicates = true ↔ PasswordHashWithInsufficientEffort m u s := by
  cases f with
  | noGeneration => exact ⟨(fun h => by cases h), fun h => (support h.1).elim⟩
  | otherInput => exact ⟨(fun h => by cases h), fun h => (support h.2.1).elim⟩
  | cheap upper minimum below =>
    obtain ⟨generated, password, ⟨cost, test, bound⟩, affordable⟩ := support
    exact ⟨fun _ => ⟨generated, password, cost, test, affordable cost (Nat.lt_of_le_of_lt bound below)⟩,
      fun _ => rfl⟩
  | sufficient lower minimum enough =>
    refine ⟨(fun h => by cases h), ?_⟩
    rintro ⟨_, _, cost, test, cheap⟩
    exact (Nat.not_lt_of_ge (Nat.le_trans enough (support.1 cost test)) (support.2 cost cheap)).elim

end PasswordHashWork
end CWE
