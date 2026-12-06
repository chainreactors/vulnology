/-! The Class contract concerns expiration specification for cached data that
the product actually uses OR supports. It does not require a cache hit, stale
data, an attacker, or a currently expired entry. Specification and adequacy
remain generic so date, time, period and other policy obligations fit without
defining the Class as a disjunction of particular implementation defects. -/
namespace CWE

structure CacheExpiration (Context : Type u) (Data : Type v) (Specification : Type w) where
  inScope : Context → Prop
  supports : Context → Data → Prop
  uses : Context → Data → Prop
  expiration : Context → Data → Option Specification
  sufficient : Context → Data → Specification → Prop

variable {Context : Type u} {Data : Type v} {Specification : Type w}

/-- CWE-1473, Class, Incomplete. `none` means a known missing specification;
unavailable source observations must not construct such a known absence. -/
def ImproperExpirationOfCachedData
    (m : CacheExpiration Context Data Specification) (context : Context) : Prop :=
  m.inScope context ∧ ∃ data, (m.supports context data ∨ m.uses context data) ∧
    ¬ ∃ specification, m.expiration context data = some specification ∧
      m.sufficient context data specification

theorem sufficientCacheExpiration_excludes_1473
    {m : CacheExpiration Context Data Specification} {context}
    (proper : ∀ data, m.supports context data ∨ m.uses context data →
      ∃ specification, m.expiration context data = some specification ∧
        m.sufficient context data specification) : ¬ ImproperExpirationOfCachedData m context := by
  rintro ⟨_, data, active, insufficient⟩
  exact insufficient (proper data active)

theorem unsupportedUnusedCache_excludes_1473
    {m : CacheExpiration Context Data Specification} {context}
    (inactive : ∀ data, ¬ m.supports context data ∧ ¬ m.uses context data) :
    ¬ ImproperExpirationOfCachedData m context := by
  rintro ⟨_, data, active, _⟩
  exact active.elim (inactive data).1 (inactive data).2

end CWE
