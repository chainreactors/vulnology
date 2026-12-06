namespace CWE

/-- Address and Value are the independently reviewed address space and
store-value width at this site. A choice denotes an actor-selectable input
or history. Establishing a store means this choice controls the effect,
including both operands together, under the fixed environment. -/
structure WriteChoice (Site Actor Choice Address Value : Type) where
  reviewedDomain : Site → Prop
  adversary : Site → Actor → Prop
  available : Site → Actor → Choice → Prop
  establishes : Site → Choice → Address → Value → Prop

def WriteChoice.CanStore (m : WriteChoice S A C D V) (s : S) (a : A) (d : D) (v : V) :=
  ∃ c, m.available s a c ∧ m.establishes s c d v

/-- CWE-123. Independent selection covers the product of both nontrivial
domains, with admissible choices for this one actor and site. The domain
cannot be inferred by collecting the addresses and values in a trace. -/
def WriteWhatWhereCondition (m : WriteChoice S A C D V) (s : S) (a : A) :=
  m.reviewedDomain s ∧ m.adversary s a ∧ (∃ d₁ d₂ : D, d₁ ≠ d₂) ∧ (∃ v₁ v₂ : V, v₁ ≠ v₂) ∧
    ∀ d v, m.CanStore s a d v

namespace WriteChoice

theorem excluded_pair {m : WriteChoice S A C D V} {s a} (d : D) (v : V)
    (impossible : ¬ m.CanStore s a d v) : ¬ WriteWhatWhereCondition m s a :=
  fun ability => impossible (ability.2.2.2.2 d v)

theorem fixed_value {m : WriteChoice S A C D V} {s a} (d : D) {written other : V}
    (different : other ≠ written)
    (only : ∀ c v, m.available s a c → m.establishes s c d v → v = written) :
    ¬ WriteWhatWhereCondition m s a := by
  apply excluded_pair d other
  rintro ⟨c, allowed, effect⟩
  exact different (only c other allowed effect)

/-- Independent marginal observations can coexist with a forbidden joint
pair. Even the existence of effective writes for every single projection
does not repair absence of that pair for the same actor. -/
theorem projections_do_not_suffice {m : WriteChoice S A C D V} {s a}
    (addresses : ∀ d, ∃ v, m.CanStore s a d v) (values : ∀ v, ∃ d, m.CanStore s a d v)
    {d v} (missing : ¬ m.CanStore s a d v) :
    (∀ d, ∃ v, m.CanStore s a d v) ∧ (∀ v, ∃ d, m.CanStore s a d v) ∧ ¬ WriteWhatWhereCondition m s a :=
  ⟨addresses, values, excluded_pair d v missing⟩

end WriteChoice
end CWE
