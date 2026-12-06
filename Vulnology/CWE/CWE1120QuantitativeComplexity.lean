namespace CWE

/-- Evaluate one approved quantitative measure on the selected code scope.
The comparison defines what exceeds the independently approved limit, in the
units of that measure. An unsuccessful measurement establishes no finding. -/
def ExcessiveCodeComplexity {Source Failure Amount Limit : Type}
    (measure : Source → Except Failure Amount) (above : Amount → Limit → Prop)
    (source : Source) (approved : Limit) : Prop :=
  ∃ actual ∈ (measure source).toOption, above actual approved

instance {Source Failure Amount Limit : Type}
    (measure : Source → Except Failure Amount) (above : Amount → Limit → Prop)
    [decision : ∀ actual approved, Decidable (above actual approved)] (source : Source) (approved : Limit) :
    Decidable (ExcessiveCodeComplexity measure above source approved) := by
  unfold ExcessiveCodeComplexity
  infer_instance

/-- A negative assessment requires a successful measurement of the same scope.
An exception is neither a successful negative assessment nor a zero score. -/
def CodeComplexityWithinLimit {Source Failure Amount Limit : Type}
    (measure : Source → Except Failure Amount) (above : Amount → Limit → Prop)
    (source : Source) (approved : Limit) : Prop :=
  ∃ actual ∈ (measure source).toOption, ¬ above actual approved

instance {Source Failure Amount Limit : Type}
    (measure : Source → Except Failure Amount) (above : Amount → Limit → Prop)
    [decision : ∀ actual approved, Decidable (above actual approved)] (source : Source) (approved : Limit) :
    Decidable (CodeComplexityWithinLimit measure above source approved) := by
  unfold CodeComplexityWithinLimit
  infer_instance

theorem complexity_within_limit_excludes_excess {Source Failure Amount Limit : Type}
    {measure : Source → Except Failure Amount} {above : Amount → Limit → Prop}
    {source : Source} {approved : Limit}
    (within : CodeComplexityWithinLimit measure above source approved) :
    ¬ ExcessiveCodeComplexity measure above source approved := by
  rintro ⟨actual, measured, exceeded⟩
  obtain ⟨other, withinMeasured, notExceeded⟩ := within
  have same : actual = other := Option.some.inj (measured.symm.trans withinMeasured)
  exact notExceeded (same ▸ exceeded)

namespace CodeComplexity

def checkedCount {A : Type} (complete : A → Bool) (count : A → Nat) (a : A) : Except Unit Nat :=
  if complete a then .ok (count a) else .error ()

theorem exceeds_count_iff {A : Type} (complete : A → Bool) (count : A → Nat) (a : A) (n : Nat) :
    ExcessiveCodeComplexity (checkedCount complete count) (fun actual limit => limit < actual) a n ↔
      complete a = true ∧ n < count a := by
  cases h : complete a <;> simp [ExcessiveCodeComplexity, checkedCount, Except.toOption, h]

end CodeComplexity
end CWE
