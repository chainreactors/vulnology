namespace CWE

inductive ResourceFlow where | consumed | produced
  deriving DecidableEq

/-- Amount is measured in the unit of the named resource and direction. -/
structure ResourceImpact (Resource : Type) where
  resource : Resource
  flow : ResourceFlow
  amount : Nat

/-- An occurrence identifies the inducing actor and either one operation or a jointly feasible window.
Work is the effective investment enforced on that actor for this effect.
An unrelated cost or a voluntarily supplied credential cannot satisfy a gate. -/
structure ResourceExchange (Occurrence Resource Work : Type) where
  inducible : Occurrence → ResourceImpact Resource → Prop
  excessive : Occurrence → ResourceImpact Resource → Prop
  investment : Occurrence → ResourceImpact Resource → Work
  covers : Occurrence → ResourceImpact Resource → Work → Prop
  requiresAuthority : Occurrence → ResourceImpact Resource → Prop

def ResourceExchange.unbalanced (m : ResourceExchange O R W) (o : O) (q : ResourceImpact R) : Prop :=
  m.inducible o q ∧ m.excessive o q ∧ ¬ m.covers o q (m.investment o q) ∧ ¬ m.requiresAuthority o q

def AsymmetricResourceConsumption (m : ResourceExchange O R W) : Prop :=
  ∃ o q, m.unbalanced o q

theorem ResourceExchange.controlled {m : ResourceExchange O R W}
    (guarded : ∀ o q, m.inducible o q → m.excessive o q →
      m.covers o q (m.investment o q) ∨ m.requiresAuthority o q) : ¬ AsymmetricResourceConsumption m := by
  rintro ⟨o, q, cause, excess, unpaid, unchecked⟩
  exact (guarded o q cause excess).elim unpaid unchecked

/-- A single reviewed effect. The comparison policy fixes comparable actor
work units; equality with the limit is within the permitted quantity. -/
def ResourceExchange.metered (occurrence : O) (q : ResourceImpact R) (ceiling investment : Nat)
    (reachable requiresAuthority : Prop) : ResourceExchange O R Nat where
  inducible atOp actual := atOp = occurrence ∧ reachable ∧ actual = q
  excessive _ actual := ceiling < actual.amount
  investment _ _ := investment
  covers _ actual spent := actual.amount ≤ spent
  requiresAuthority _ _ := requiresAuthority

theorem ResourceExchange.metered_iff (occurrence : O) (q : ResourceImpact R) (ceiling investment : Nat)
    (reachable requiresAuthority : Prop) :
    AsymmetricResourceConsumption (metered occurrence q ceiling investment reachable requiresAuthority) ↔
      reachable ∧ ceiling < q.amount ∧ investment < q.amount ∧ ¬ requiresAuthority := by
  constructor
  · rintro ⟨_, _, ⟨rfl, r, rfl⟩, excess, unpaid, unchecked⟩
    exact ⟨r, excess, Nat.lt_of_not_ge unpaid, unchecked⟩
  · rintro ⟨r, excess, unpaid, unchecked⟩
    exact ⟨occurrence, q, ⟨rfl, r, rfl⟩, excess, Nat.not_le_of_lt unpaid, unchecked⟩

theorem ResourceExchange.covered_excludes_amplification (o : O) (q : ResourceImpact R)
    (ceiling investment : Nat) (reachable gated : Prop) (paid : q.amount ≤ investment) :
    ¬ AsymmetricResourceConsumption (metered o q ceiling investment reachable gated) := by
  intro bad
  exact (Nat.not_lt_of_ge paid) ((metered_iff ..).mp bad).2.2.1

def ResourceExchange.observed (charge : S → O → Option (ResourceImpact R))
    (source : S) (occurrence : O) (impact : ResourceImpact R) (limit spent : Nat)
    (reachable gated : Prop) : ResourceExchange O R Nat :=
  metered occurrence impact limit spent (charge source occurrence = some impact ∧ reachable) gated

theorem ResourceExchange.observed_amplifies {charge : S → O → Option (ResourceImpact R)}
    {source occurrence impact limit spent floor reachable gated}
    (measured : charge source occurrence = some impact) (induced : reachable)
    (cost : floor ≤ impact.amount) (over : limit < floor) (cheap : spent ≤ limit) (ungated : ¬ gated) :
    AsymmetricResourceConsumption (observed charge source occurrence impact limit spent reachable gated) :=
  (metered_iff ..).mpr ⟨⟨measured, induced⟩, Nat.lt_of_lt_of_le over cost,
    Nat.lt_of_le_of_lt cheap (Nat.lt_of_lt_of_le over cost), ungated⟩

theorem ResourceExchange.unobserved_excludes {charge : S → O → Option (ResourceImpact R)}
    {source occurrence impact limit spent reachable gated}
    (missing : charge source occurrence = none) :
    ¬ AsymmetricResourceConsumption (observed charge source occurrence impact limit spent reachable gated) := by
  intro bad
  have recorded := ((metered_iff ..).mp bad).1.1
  rw [missing] at recorded
  contradiction

/-- A jointly inducible window of charges to one resource in one direction.
Both output and compulsory work are additive in the chosen units. The
window's reachability and authorization policy are supplied independently. -/
def ResourceExchange.window (occurrence : O) (resource : R) (flow : ResourceFlow)
    (events : List E) (amount work : E → Nat) (ceiling : Nat) (jointlyReachable gated : Prop) :=
  metered occurrence ⟨resource, flow, (events.map amount).sum⟩ ceiling
    (events.map work).sum jointlyReachable gated

theorem ResourceExchange.window_iff (occurrence : O) (resource : R) (flow : ResourceFlow)
    (events : List E) (amount work : E → Nat) (ceiling : Nat) (jointlyReachable gated : Prop) :
    AsymmetricResourceConsumption (window occurrence resource flow events amount work ceiling jointlyReachable gated) ↔
      jointlyReachable ∧ ceiling < (events.map amount).sum ∧ (events.map work).sum < (events.map amount).sum ∧ ¬ gated :=
  metered_iff ..

end CWE
