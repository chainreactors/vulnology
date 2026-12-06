/- Append after transition-system.lean. Two prepares may both pass against
   the same capacity snapshot, then both commit without rechecking. -/
namespace CheckUseRace

structure State where
  used : Nat
  pending : List Nat

inductive Event where
  | prepare (amount : Nat)
  | commit

def initial : State := ⟨0, []⟩
def Safe (limit : Nat) (s : State) : Prop := s.used ≤ limit

inductive Buggy (limit : Nat) : State → Event → State → Prop where
  | prepare {s amount} : s.used + amount ≤ limit →
      Buggy limit s (.prepare amount) ⟨s.used, amount :: s.pending⟩
  | commit {used amount rest} :
      Buggy limit ⟨used, amount :: rest⟩ .commit ⟨used + amount, rest⟩

/- A family of counterexamples for every overcommitting amount/limit pair,
   rather than a single concrete trace. -/
theorem race_family (limit amount : Nat) (fits : amount ≤ limit)
    (over : limit < amount + amount) :
    TransitionSystem.Vulnerable (Buggy limit) (Safe limit) initial := by
  refine ⟨[.prepare amount, .prepare amount, .commit, .commit], ⟨0 + amount + amount, []⟩,
    .cons (.prepare (by simpa [initial] using fits))
      (.cons (.prepare (by simpa [initial] using fits))
        (.cons .commit (.cons .commit (.nil _)))), ?_⟩
  simpa [Safe, Nat.not_le] using over

/- Recheck at commit, atomically with the effect. This describes the required
   semantics; it does not prove an external database provides that atomicity. -/
inductive Fixed (limit : Nat) : State → Event → State → Prop where
  | prepare {s amount} : s.used + amount ≤ limit →
      Fixed limit s (.prepare amount) ⟨s.used, amount :: s.pending⟩
  | commit {used amount rest} : used + amount ≤ limit →
      Fixed limit ⟨used, amount :: rest⟩ .commit ⟨used + amount, rest⟩

theorem fixed_preserves (limit : Nat) : ∀ s e t, Fixed limit s e t → Safe limit s → Safe limit t := by
  intro s e t move valid
  cases move with
  | prepare => exact valid
  | commit bounded => exact bounded

theorem fixed_all_histories_safe (limit : Nat) :
    ¬ TransitionSystem.Vulnerable (Fixed limit) (Safe limit) initial :=
  TransitionSystem.invariant_excludes_violation (Nat.zero_le _) (fixed_preserves limit)

theorem one_commit_is_safe (limit amount : Nat) (fits : amount ≤ limit) :
    Safe limit ⟨amount, [amount]⟩ := fits

theorem concrete_overcommit :
    TransitionSystem.Vulnerable (Buggy 100) (Safe 100) initial := race_family 100 60 (by decide) (by decide)

end CheckUseRace
