namespace CWE.LiteralConstants

inductive Notation (Symbol : Type) where
  | literal
  | symbolic (name : Symbol)
  deriving DecidableEq

/-- Value equality does not identify an inline literal with a symbolic use. -/
structure Use (Site Value Symbol : Type) where
  site : Site
  value : Value
  form : Notation Symbol
  deriving DecidableEq

/-- A literal occurrence at a relevant use site. The relevance predicate is
supplied independently of spelling and value equality. -/
def containsLiteralWhere {Site Value Symbol : Type}
    (uses : List (Use Site Value Symbol)) (relevant : Site → Prop) : Prop :=
  ∃ use ∈ uses, relevant use.site ∧ use.form = .literal

instance {Site Value Symbol : Type} [DecidableEq Site] [DecidableEq Value] [DecidableEq Symbol]
    (uses : List (Use Site Value Symbol)) (relevant : Site → Prop)
    [DecidablePred relevant] : Decidable (containsLiteralWhere uses relevant) := by
  unfold containsLiteralWhere
  infer_instance

theorem noRelevantUses_excludes_literal
    {uses : List (Use Site Value Symbol)} {relevant : Site → Prop}
    (excluded : ∀ use ∈ uses, ¬ relevant use.site) : ¬ containsLiteralWhere uses relevant := by
  rintro ⟨use, present, included, _⟩
  exact excluded use present included

theorem symbolicUses_excludes_literal
    {uses : List (Use Site Value Symbol)} {relevant : Site → Prop}
    (symbolic : ∀ use ∈ uses, use.form ≠ .literal) : ¬ containsLiteralWhere uses relevant := by
  rintro ⟨use, present, _, literal⟩
  exact symbolic use present literal

end CWE.LiteralConstants
