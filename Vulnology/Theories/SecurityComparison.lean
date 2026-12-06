namespace SecurityComparison

/-- A stricter available interpretation or value requires evidence in just
one direction of the approved comparison for this context. -/
abbrev StrongerAvailable {Value : Type u} (possible : Value → Prop)
    (atLeastAsSecure : Value → Value → Prop) (chosen : Value) : Prop :=
  ∃ other, possible other ∧ atLeastAsSecure other chosen ∧ ¬ atLeastAsSecure chosen other

end SecurityComparison
