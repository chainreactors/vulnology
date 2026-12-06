namespace CWE

/-- One possible assignment of identifiers to the resources used together in
a context. A collision must use the same assignment and namespace. -/
structure ResourceIdentifiers (Context Assignment Resource Identifier : Type) where
  possible : Context → Assignment → Prop
  used : Context → Assignment → Resource → Prop
  named : Context → Assignment → Resource → Identifier → Prop
  requiresUnique : Context → Identifier → Prop

abbrev ResourceIdentifiers.Shares (m : ResourceIdentifiers C W R I) (c : C) (w : W) (key : I) : Prop :=
  ∃ a b, a ≠ b ∧ m.used c w a ∧ m.named c w a key ∧ m.used c w b ∧ m.named c w b key

/-- CWE-694. Distinct resources may share an identifier within a context
that requires it to be unique. The two resources can return equal values. -/
def UseOfMultipleResourcesWithDuplicateIdentifier (m : ResourceIdentifiers C W R I) (c : C) : Prop :=
  ∃ key w, m.requiresUnique c key ∧ m.possible c w ∧ m.Shares c w key

theorem unique_assignments_exclude_duplicate_resources (m : ResourceIdentifiers C W R I) (c : C)
    (unique : ∀ key w, m.requiresUnique c key → m.possible c w →
      ∀ a b, m.used c w a → m.named c w a key → m.used c w b → m.named c w b key → a = b) :
    ¬ UseOfMultipleResourcesWithDuplicateIdentifier m c := by
  rintro ⟨key, w, required, possible, a, b, different, ua, na, ub, nb⟩
  exact different (unique key w required possible a b ua na ub nb)

end CWE
