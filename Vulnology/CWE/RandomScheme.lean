namespace CWE

/-- A law describes the values generated at one use of a scheme. A site may
apply different schemes under different conditions. -/
structure RandomScheme (Site Law : Type) where
  applied : Site → Law → Prop

def RandomScheme.Failure (m : RandomScheme S L) (s : S) (defect : L → Prop) : Prop :=
  ∃ law, m.applied s law ∧ defect law

def RandomScheme.observed (law : L) : RandomScheme Unit L := ⟨fun _ actual => actual = law⟩

@[simp] theorem RandomScheme.observed_iff (law : L) (defect : L → Prop) :
    (observed law).Failure () defect ↔ defect law := by
  simp [Failure, observed]

/-- The security operation relies on unpredictability, consumes a value from
this law and has an independently specified distribution-quality requirement. -/
structure RandomUse (Site Law : Type) where
  relies : Site → Prop
  consumes : Site → Law → Prop
  adequate : Site → Law → Prop

def UseOfInsufficientlyRandomValues (m : RandomScheme S L) (s : S) (use : RandomUse S L) : Prop :=
  m.Failure s fun law => use.relies s ∧ use.consumes s law ∧ ¬ use.adequate s law

/-- The measure supplies its own units and comparison. An unavailable reading
cannot witness a violation. -/
structure EntropyRule (Law Reading Limit : Type) where
  measure : Law → Option Reading
  below : Reading → Limit → Prop
  minimum : Limit

def EntropyRule.shortfall (r : EntropyRule L R T) (law : L) : Prop :=
  ∃ x ∈ r.measure law, r.below x r.minimum

def InsufficientEntropy (m : RandomScheme S L) (s : S) (r : EntropyRule L R T) : Prop :=
  m.Failure s r.shortfall

/-- The enumeration certifies both directions against independently defined
reachability, as well as distinctness. A sample list cannot supply this evidence. -/
structure ExactRandomSpace (V : Type) (possible : V → Prop) where
  values : List V
  distinct : values.Nodup
  complete : ∀ v, v ∈ values ↔ possible v

theorem ExactRandomSpace.same_length {possible : V → Prop} (a b : ExactRandomSpace V possible) :
    a.values.length = b.values.length := by
  classical
  have count (v : V) (xs : List V) (distinct : xs.Nodup) :
      xs.count v = if v ∈ xs then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
      by_cases eq : x = v
      · subst x
        simp [List.count_cons, ih nodup, absent]
      · simp [List.count_cons, ih nodup, eq, Ne.symm eq]
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro v
  rw [count v _ a.distinct, count v _ b.distinct]
  simp only [a.complete, b.complete]

structure SpaceRule (Law Value : Type) where
  possible : Law → Value → Prop
  enumerate : (law : Law) → Option (ExactRandomSpace Value (possible law))
  minimum : Nat

def SpaceRule.shortfall (r : SpaceRule L V) (law : L) : Prop :=
  ∃ space ∈ r.enumerate law, space.values.length < r.minimum

def SmallSpaceOfRandomValues (m : RandomScheme S L) (s : S) (r : SpaceRule L V) : Prop :=
  m.Failure s r.shortfall

/-- A child transfers only for its own applied law and consumer requirement. -/
theorem RandomScheme.securityUse_of_failure {m : RandomScheme S L} {s : S} {defect : L → Prop}
    {use : RandomUse S L} (failure : m.Failure s defect) (relies : use.relies s)
    (uses : ∀ law, m.applied s law → defect law → use.consumes s law ∧ ¬ use.adequate s law) :
    UseOfInsufficientlyRandomValues m s use := by
  obtain ⟨law, applied, bad⟩ := failure
  exact ⟨law, applied, relies, uses law applied bad⟩

end CWE
