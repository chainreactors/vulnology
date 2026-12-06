namespace CWE

/-- Scope and use identities for one declaration. The interpreter supplies
the lexical scopes and the complete occurrences of this binding. -/
structure VariableScope (Scope Site : Type) where
  declared : Scope
  scopes : List Scope
  uses : List Site

def DeclarationOfVariableWithUnnecessarilyWideScope (v : VariableScope Scope Site)
    (encloses : Scope → Scope → Bool) (containsSite : Scope → Site → Bool) : Prop :=
  v.uses.isEmpty = false ∧ ∃ scope ∈ v.scopes, scope ≠ v.declared ∧ encloses v.declared scope = true ∧
    ∀ site ∈ v.uses, containsSite scope site = true

instance [DecidableEq Scope] (v : VariableScope Scope Site) (encloses : Scope → Scope → Bool)
    (containsSite : Scope → Site → Bool) :
    Decidable (DeclarationOfVariableWithUnnecessarilyWideScope v encloses containsSite) := by
  unfold DeclarationOfVariableWithUnnecessarilyWideScope
  infer_instance

/-- A narrower scope must cover every use. An outside use for each candidate
excludes the weakness, even if every use has some local scope of its own. -/
theorem VariableScope.excluded_by_uses (v : VariableScope Scope Site)
    (encloses : Scope → Scope → Bool) (containsSite : Scope → Site → Bool)
    (outside : ∀ s ∈ v.scopes, s ≠ v.declared → encloses v.declared s = true →
      ∃ site ∈ v.uses, containsSite s site = false) :
    ¬ DeclarationOfVariableWithUnnecessarilyWideScope v encloses containsSite := by
  rintro ⟨_, s, hs, ne, inside, covers⟩
  obtain ⟨site, used, no⟩ := outside s hs ne inside
  simpa [no] using covers site used

end CWE
