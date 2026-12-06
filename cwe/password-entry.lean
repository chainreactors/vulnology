namespace CWE

/-- The attribution is to one presentation of entered characters. A mask glyph
may coincide with an input character without having displayed it verbatim. -/
inductive EntryEcho where
  | literal | substituted | suppressed
  deriving DecidableEq

structure PasswordEntry (Information Carrier : Type) where
  information : Information
  display : Carrier
  isPassword : Bool
  duringEntry : Option EntryEcho

abbrev MissingPasswordFieldMasking (e : PasswordEntry I C) : Prop :=
  e.isPassword = true ∧ e.duringEntry = some .literal

def PasswordEntry.unmasked (e : PasswordEntry I C) : Bool :=
  e.isPassword && e.duringEntry == some .literal

theorem PasswordEntry.visible_iff (e : PasswordEntry I C) :
    e.unmasked = true ↔ MissingPasswordFieldMasking e := by
  simp [PasswordEntry.unmasked, MissingPasswordFieldMasking]

theorem PasswordEntry.boundaries (i : I) (c : C) :
    MissingPasswordFieldMasking ⟨i, c, true, some .literal⟩ ∧
    ¬ MissingPasswordFieldMasking ⟨i, c, false, some .literal⟩ ∧
    ¬ MissingPasswordFieldMasking ⟨i, c, true, some .substituted⟩ ∧
    ¬ MissingPasswordFieldMasking ⟨i, c, true, some .suppressed⟩ ∧
    ¬ MissingPasswordFieldMasking ⟨i, c, true, none⟩ := by simp [MissingPasswordFieldMasking]

end CWE
