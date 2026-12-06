import Vulnology.Mod.ExceptionalHandling
import Vulnology.CWE.IncompleteCleanupModel

namespace CWE.ThrownCleanup

/-- The state contract belongs to the throwing operation and its cleanup boundary.
A missing boundary sample supplies no evidence of failed restoration. -/
structure Model (Site Exception State Moment Value : Type) where
  exceptions : ExceptionalConditions Site Exception
  boundary : Site → Exception → Moment → Prop
  due : Site → Exception → State → Moment → Prop
  observed : Site → State → Moment → Option Value
  accepts : Site → Exception → State → Moment → Value → Bool

/-- View the observed state at one selected boundary as the outcome of handling the exception. -/
def Model.handling (m : Model S E R T V) (r : R) (t : T) : ExceptionalConditionHandling S E V :=
  { m.exceptions with
    responded := fun s e response => m.boundary s e t ∧ response.isSome ∧ m.observed s r t = response
    intended := fun s e response => ∀ v, response = some v → m.due s e r t → m.accepts s e r t v = true }

/-- Evidence required to relate a state component to the supporting-resource contract. -/
structure ResourceHistory (R T : Type) extends EventOrder.Strict T where
  supporting : R → Prop
  used : R → T → Prop
  remains : R → T → Prop

def Model.cleanup (m : Model S E R T V) (h : ResourceHistory R T) (s : S) (e : E) :
    SupportingResourceCleanup R T :=
  { h.toStrict with
    inScope := fun _ t => m.exceptions.inScope s ∧ m.boundary s e t
    temporaryOrSupporting := h.supporting
    used := h.used
    cleanupDue := m.due s e
    remains := h.remains
    completedAsRequired := fun r t => (m.observed s r t).map (m.accepts s e r t) }

end CWE.ThrownCleanup

namespace CWE

/-- CWE-460, including omissions and cleanup that executes but yields the wrong state. -/
def ImproperCleanupOnThrownException (m : ThrownCleanup.Model S E R T V) (s : S) (e : E) (r : R) (t : T) : Prop :=
  m.exceptions.inScope s ∧ m.exceptions.reached s ∧ m.exceptions.holds s e ∧ m.boundary s e t ∧
    m.due s e r t ∧ ∃ v, m.observed s r t = some v ∧ m.accepts s e r t v = false

namespace ThrownCleanup

theorem to_755 {m : Model S E R T V} {s e r t} (bad : ImproperCleanupOnThrownException m s e r t)
    (exceptional : m.exceptions.unusual s e) : ImproperExceptionalConditionHandling (m.handling r t) s := by
  rcases bad with ⟨scope,reached,thrown,boundary,due,v,actual,wrong⟩
  refine ⟨scope,reached,e,some v,exceptional,thrown,⟨boundary,rfl,actual⟩,?_⟩
  intro intended
  have accepted := intended v rfl due
  rw [wrong] at accepted
  contradiction

theorem to_459 {m : Model S E R T V} {s e r t} (bad : ImproperCleanupOnThrownException m s e r t)
    (h : ResourceHistory R T) (supporting : h.supporting r) (used : ∃ u, h.before u t ∧ h.used r u)
    (remaining : h.remains r t) : IncompleteCleanup (m.cleanup h s e) r t := by
  rcases bad with ⟨scope,_,_,boundary,due,v,actual,wrong⟩
  exact ⟨⟨scope,boundary⟩,supporting,used,due,remaining,by simp [Model.cleanup,actual,wrong]⟩

end ThrownCleanup
end CWE
