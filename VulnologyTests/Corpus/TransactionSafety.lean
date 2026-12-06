import Vulnology.Theories.TransitionSystem
import VulnologyTests.Assert

/-! Native Lean 4 transition-system & transaction-safety corpus tests. -/
/- Append after transition-system.lean. A reusable resource ledger profile:
   capture/refund, capacity, per-key idempotency, arbitrary-length histories. -/
namespace TransactionSafety

structure State where
  spent : Nat
  refunded : Nat
  effects : Nat → Nat

inductive Event where
  | capture (key amount : Nat)
  | refund (amount : Nat)

def bump (effects : Nat → Nat) (key : Nat) : Nat → Nat :=
  fun other => if other = key then effects other + 1 else effects other

def capture (s : State) (key amount : Nat) : State :=
  ⟨s.spent + amount, s.refunded, bump s.effects key⟩

def refund (s : State) (amount : Nat) : State :=
  { s with refunded := s.refunded + amount }

def Safe (limit : Nat) (s : State) : Prop :=
  s.spent ≤ limit ∧ s.refunded ≤ s.spent ∧ ∀ key, s.effects key ≤ 1

inductive Step (limit : Nat) : State → Event → State → Prop where
  | capture {s key amount} : s.effects key = 0 → s.spent + amount ≤ limit →
      Step limit s (.capture key amount) (capture s key amount)
  | replay {s key amount} : 0 < s.effects key → Step limit s (.capture key amount) s
  | refund {s amount} : s.refunded + amount ≤ s.spent →
      Step limit s (.refund amount) (refund s amount)

theorem preserves (limit : Nat) : ∀ s e t, Step limit s e t → Safe limit s → Safe limit t := by
  intro s e t move valid
  rcases valid with ⟨capacity, refunds, effects⟩
  cases move with
  | capture fresh budget =>
    rename_i key amount
    refine ⟨budget, ?_, ?_⟩
    · dsimp [capture]; omega
    · intro other
      by_cases same : other = key
      · subst other; simp [capture, bump, fresh]
      · simpa [capture, bump, same] using effects other
  | replay => exact ⟨capacity, refunds, effects⟩
  | refund bounded => exact ⟨capacity, bounded, effects⟩

def initial : State := ⟨0, 0, fun _ => 0⟩

theorem initial_safe (limit : Nat) : Safe limit initial := by
  exact ⟨Nat.zero_le _, Nat.le_refl _, fun _ => by change 0 ≤ 1; decide⟩

theorem all_histories_safe (limit : Nat) {events final}
    (execution : TransitionSystem.Runs (Step limit) initial events final) : Safe limit final :=
  TransitionSystem.invariant (preserves limit) (initial_safe limit) execution

theorem no_violation (limit : Nat) :
    ¬ TransitionSystem.Vulnerable (Step limit) (Safe limit) initial :=
  TransitionSystem.invariant_excludes_violation (initial_safe limit) (preserves limit)

/- A capacity check alone still allows duplicate side effects. -/
inductive ReplayBug (limit : Nat) : State → Event → State → Prop where
  | capture {s key amount} : s.spent + amount ≤ limit →
      ReplayBug limit s (.capture key amount) (capture s key amount)

theorem duplicate_effect_witness :
    TransitionSystem.Vulnerable (ReplayBug 100) (Safe 100) initial := by
  refine ⟨[.capture 7 30, .capture 7 30], capture (capture initial 7 30) 7 30,
    .cons (.capture (by decide)) (.cons (.capture (by decide)) (.nil _)), ?_⟩
  intro valid
  have bound := valid.2.2 7
  change 2 ≤ 1 at bound
  omega

/- Legitimate distinct-key captures do not demonstrate a violation. -/
theorem distinct_keys_are_safe : Safe 100 (capture (capture initial 7 30) 8 30) := by
  apply preserves 100 _ _ _ (.capture (by decide) (by decide))
  exact preserves 100 _ _ _ (.capture (by decide) (by decide)) (initial_safe 100)

/- Refunding without an aggregate bound violates the same reusable invariant. -/
inductive RefundBug : State → Event → State → Prop where
  | refund {s amount} : amount ≤ s.spent → RefundBug s (.refund amount) (refund s amount)

theorem aggregate_refund_witness :
    TransitionSystem.Vulnerable RefundBug (Safe 100) (capture initial 7 60) := by
  refine ⟨[.refund 40, .refund 40], refund (refund (capture initial 7 60) 40) 40,
    .cons (.refund (by decide)) (.cons (.refund (by decide)) (.nil _)), ?_⟩
  intro valid
  have bound := valid.2.1
  change 80 ≤ 60 at bound
  omega

end TransactionSafety

namespace VulnologyTests.Corpus.TransactionSafety

theorem check_refinement : (
∀ {C A E : Type} (impl : C → E → C → Prop) (policy : A → E → A → Prop) (safe : A → Prop) (project : C → A), (∀ s e t, impl s e t → policy (project s) e (project t)) → (∀ s e t, policy s e t → safe s → safe t) → ∀ initial, safe (project initial) → ¬ TransitionSystem.Vulnerable impl (fun s => safe (project s)) initial
) :=
by intro C A E impl policy safe project sim preserves initial start; exact TransitionSystem.refinement_excludes_violation project sim preserves start

theorem check_transaction_safe : (
∀ limit, ¬ TransitionSystem.Vulnerable (TransactionSafety.Step limit) (TransactionSafety.Safe limit) TransactionSafety.initial
) :=
TransactionSafety.no_violation

theorem check_duplicate_effect : (
TransitionSystem.Vulnerable (TransactionSafety.ReplayBug 100) (TransactionSafety.Safe 100) TransactionSafety.initial
) :=
TransactionSafety.duplicate_effect_witness

theorem check_aggregate_refund : (
TransitionSystem.Vulnerable TransactionSafety.RefundBug (TransactionSafety.Safe 100) (TransactionSafety.capture TransactionSafety.initial 7 60)
) :=
TransactionSafety.aggregate_refund_witness

theorem check_distinct_keys : (
TransactionSafety.Safe 100 (TransactionSafety.capture (TransactionSafety.capture TransactionSafety.initial 7 30) 8 30)
) :=
TransactionSafety.distinct_keys_are_safe

expect_proof_error
example : (
TransitionSystem.Vulnerable (TransactionSafety.Step 100) (TransactionSafety.Safe 100) TransactionSafety.initial
) :=
TransactionSafety.duplicate_effect_witness

end VulnologyTests.Corpus.TransactionSafety
