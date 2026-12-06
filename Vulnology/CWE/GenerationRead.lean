import Vulnology.Mod.PointerHistory
import Vulnology.Theories.ObservedCall

namespace CWE.ResourceTrace.GenerationRead
open Record

/-- Allocation, retirement and replacement precede the observed read on a
single reused cell. An empty read trace contributes only an observation. -/
def records (old : Nat) (ticket : Option Nat) : List Record :=
  [.allocate old 0, .deallocate old, .allocate (old + 1) 0,
    match ticket with | none => .observe | some t => .dereference t 0]

abbrev current : Fin 4 := ⟨3, by decide⟩

abbrev expired (old : Nat) (ticket : Option Nat) (p : Nat) : Prop :=
  ExpiredPointerDereference (pointers (records old ticket)) p current

private theorem final_dereference (old p : Nat) (via : Option Nat) :
    (pointers (records old via)).dereferences p current ↔ via = some p := by
  change (∃ a : Nat, (match via with | none => Record.observe | some t => .dereference t 0) = .dereference p a) ↔ _
  cases via <;> simp

theorem old_iff (old : Nat) (via : Option Nat) :
    expired old via old ↔ via = some old := by
  constructor
  · intro h
    exact (final_dereference old old via).mp h.2.1
  · rintro rfl
    refine ⟨trivial, ⟨0, rfl⟩, ?_, (⟨0, by decide⟩ : Fin 4), by change 0 < 3; decide, ?_⟩
    · intro valid
      exact valid.2 ⟨(⟨1, by decide⟩ : Fin 4), by change 1 ≤ 3; decide, Or.inl (by change (old == old) = true; simp)⟩
    · refine ⟨⟨(⟨0, by decide⟩ : Fin 4), Nat.le_refl _, by change (old == old) = true; simp⟩, ?_⟩
      rintro ⟨i, earlier, invalid⟩
      have index : i.val = 0 := Nat.eq_zero_of_le_zero earlier
      have same : i = (⟨0, by decide⟩ : Fin 4) := Fin.ext index
      subst i
      rcases invalid with released | expired | revoked
      · cases released
      · cases expired
      · cases revoked

theorem fresh_valid (old : Nat) (via : Option Nat) :
    (pointers (records old via)).valid (old + 1) current := by
  refine ⟨⟨(⟨2, by decide⟩ : Fin 4), by change 2 ≤ 3; decide, by change ((old + 1) == (old + 1)) = true; simp⟩, ?_⟩
  rintro ⟨i, _, invalid⟩
  have all : ∀ j : Fin 4, ¬ (history (records old via)).Invalidated (old + 1) j := by
    cases via <;> simp [Fin.forall_fin_succ, Fin.succ, ResourceHistory.Invalidated, history,
      recordAt, Record.releases, records]
  exact all i invalid

/-- A completed payload read carries its entire ordered operand trace. The
address of the single cell is zero, and the ticket carries its own generation. -/
def observed (old : Nat) (result : Except E V) (calls : List (Nat × Nat)) (p : Nat) : Prop :=
  result.isOk = true ∧ ∃ ticket, calls = [(0, ticket)] ∧ expired old (some ticket) p

theorem observed_old_iff {old : Nat} {result : Except E V} {calls} :
    observed old result calls old ↔ result.isOk = true ∧ calls = [(0, old)] := by
  constructor
  · rintro ⟨ok, t, trace, bad⟩
    have same := Option.some.inj ((old_iff _ _).mp bad)
    exact ⟨ok, same ▸ trace⟩
  · rintro ⟨ok, trace⟩
    exact ⟨ok, old, trace, (old_iff _ _).mpr rfl⟩

theorem fresh_excluded (old : Nat) (result : Except E V) (calls) :
    ¬ observed old result calls (old + 1) := by
  rintro ⟨_, via, _, bad⟩
  exact bad.2.2.1 (fresh_valid old (some via))

end CWE.ResourceTrace.GenerationRead
