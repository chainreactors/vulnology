import Vulnology.Theories.Material
import Vulnology.CWE.HashResistance

namespace CWE.DigestStrength

/-- Inclusive bounds on the resources needed to reach a particular success
probability. The named review and its units determine their interpretation. -/
structure Estimate where
  property : HashProperty
  lower : Nat
  upper : Nat
  deriving Lean.FromJson

structure Evidence where
  expected : List HashProperty
  budget : Nat
  estimates : List Estimate

/-- A positive decision uses only the reviewed upper bound. A negative decision
additionally requires a strict lower bound for every expected property. -/
def Evidence.model (e : Evidence) : HashSecurity Unit Unit Nat where
  used _ _ := True
  expected _ p := p ∈ e.expected
  withinBudget _ r := r ≤ e.budget
  reachesChance _ _ p r := ∃ v ∈ e.estimates, v.property = p ∧ v.upper ≤ r

abbrev Evidence.violation (e : Evidence) := UseOfWeakHash e.model () ()

def Evidence.test (e : Evidence) := e.estimates.any fun v => e.expected.contains v.property && v.upper ≤ e.budget

def Evidence.excluded (e : Evidence) := e.expected.all fun p =>
  e.estimates.any fun v => v.property == p && e.budget < v.lower

theorem Evidence.correct (e : Evidence) : e.test = true ↔ e.violation := by
  simp only [test, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨v,vs,required,allowed⟩
    exact ⟨trivial, v.property, required, v.upper, allowed, v, vs, rfl, Nat.le_refl _⟩
  · rintro ⟨_,p,required,r,allowed,v,vs,rfl,work⟩
    exact ⟨v,vs,required,Nat.le_trans work allowed⟩

/-- Reflect both outcomes into any security model compatible with the bounds.
An unresolved interval cannot establish a negative judgment. -/
theorem Evidence.reflect {e : Evidence} {m : HashSecurity U S R} {u s}
    (decisive : e.test = true ∨ e.excluded = true)
    (actual : m.used u s) (requires : ∀ p, m.expected u p ↔ p ∈ e.expected)
    (upper : ∀ v ∈ e.estimates, v.upper ≤ e.budget → m.Attainable u s v.property)
    (lower : ∀ v ∈ e.estimates, e.budget < v.lower → ¬ m.Attainable u s v.property) :
    e.violation ↔ UseOfWeakHash m u s := by
  rw [← Evidence.correct]
  constructor
  · intro yes
    obtain ⟨v, row, req, fits⟩ := (show ∃ v ∈ e.estimates, v.property ∈ e.expected ∧ v.upper ≤ e.budget by
      simpa [test, List.any_eq_true] using yes)
    exact ⟨actual,v.property,(requires _).mpr req,upper _ row fits⟩
  · rintro ⟨_,p,req,practical⟩
    rcases decisive with yes | closed
    · exact yes
    · have allBounds : ∀ k ∈ e.expected, ∃ v ∈ e.estimates, v.property = k ∧ e.budget < v.lower := by
        simpa [excluded, List.all_eq_true, List.any_eq_true] using closed
      obtain ⟨v,row,rfl,cost⟩ := allBounds p ((requires _).mp req)
      exact (lower _ row cost practical).elim

structure Decision extends Evidence where
  decisive : toEvidence.test = true ∨ toEvidence.excluded = true

end CWE.DigestStrength
