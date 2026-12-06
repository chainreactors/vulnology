import Vulnology.CWE.StoredPasswordRecovery
import Vulnology.CWE.PublicByteFormat

namespace CWE.PasswordColumn
open PublicByteFormat

/-- The change describes this invocation's committed entry. The reader sees the
resulting table, which may also contain records from before the invocation. -/
structure Write (Key : Type) where
  input : Bytes
  committed : Option (Key × Bytes)
  read : Key → Option Bytes

/-- Admit a single prepend (or a skipped write) only when the complete
post-state agrees with the supplied change and the original table. -/
def Write.ofPrepend (input : Bytes) (before after : List (Key × Bytes))
    (entry : Option (Key × Bytes)) (_actual : after = entry.toList ++ before)
    (read : List (Key × Bytes) → Key → Option Bytes) : Write Key :=
  ⟨input, entry, read after⟩

def handling (f : PublicByteFormat) (w : Write Key) (password : Bytes → Prop) :
    StoredPasswords Unit Bytes Bytes Key Unit where
  handling := {
    inScope _ := True
    reached _ := True
    information _ := w.input
    artifact _ := w.committed.map (fun (key, value) => (value, .stored key))
    carries := fun value input => f.decode value = input
    sensitive := password
    critical _ := False
    encryptedBefore := fun _ _ _ _ => False
    cleartext := fun value input => f.decode value = input
    cleartext_not_encrypted := fun _ _ _ _ _ => id }
  password := password

/-- A direct plan reads one selected row. The host supplies the actor's read
access and byte budget. The interpreter consumes one lookup per returned byte. -/
def recovery (f : PublicByteFormat) (w : Write Key) (password : Bytes → Prop)
    (access : Actor → Key → Prop) (budget : Actor → Nat) :
    StoredPasswordRecovery Unit Bytes Bytes Key Unit Actor Key Empty where
  passwords := handling f w password
  availableInput := fun _ actor value key plan => plan = key ∧ access actor key ∧ w.read key = some value
  feasible := fun _ actor key => ∃ value, w.read key = some value ∧ value.length ≤ budget actor
  produces := fun _ _ key => .ok ((w.read key).map f.decode)

theorem recovery_iff {f : PublicByteFormat} {w : Write Key} {password} {access : Actor → Key → Prop} {budget} :
    RecoverablePasswordStorage (recovery f w password access budget) () ↔
      password w.input ∧ ∃ key value actor, w.committed = some (key, value) ∧ w.read key = some value ∧
        access actor key ∧ value.length ≤ budget actor ∧ f.decode value = w.input := by
  constructor
  · rintro ⟨value, key, actor, plan, role, ⟨_, _, stored, same⟩, ⟨atKey, allowed, read⟩, ⟨v, seen, size⟩, _⟩
    change plan = key at atKey
    subst plan
    rw [read] at seen
    cases seen
    change w.committed.map _ = some (value, DataLocation.stored key) at stored
    cases h : w.committed with
    | none => simp [h] at stored
    | some entry =>
      obtain ⟨other, bytes⟩ := entry
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq, DataLocation.stored.injEq] at stored
      obtain ⟨rfl, rfl⟩ := stored
      exact ⟨role, _, _, actor, rfl, read, allowed, size, same⟩
  · rintro ⟨role, key, value, actor, committed, read, allowed, size, same⟩
    refine ⟨value, key, actor, key, role, ⟨trivial, trivial, ?_, same⟩,
      ⟨rfl, allowed, read⟩, ⟨value, read, size⟩, ?_⟩
    · change w.committed.map _ = _
      rw [committed]
      rfl
    · change Except.ok ((w.read key).map f.decode) = Except.ok (some w.input)
      simp [read, same]

theorem recovery_at_commit {f : PublicByteFormat} {w : Write Key} {password}
    {access : Actor → Key → Prop} {budget key}
    (commit : w.committed = some (key, f.encode w.input))
    (read : w.read key = some (f.encode w.input)) :
    RecoverablePasswordStorage (recovery f w password access budget) () ↔
      password w.input ∧ ∃ actor, access actor key ∧ w.input.length ≤ budget actor := by
  rw [recovery_iff]
  constructor
  · rintro ⟨role, k, v, a, same, _, allowed, size, _⟩
    rw [commit] at same
    cases same
    exact ⟨role, a, allowed, by simpa [PublicByteFormat.encode] using size⟩
  · rintro ⟨role, a, allowed, size⟩
    exact ⟨role, key, _, a, commit, read, allowed, by simpa [PublicByteFormat.encode] using size, f.roundTrip _⟩

end CWE.PasswordColumn
