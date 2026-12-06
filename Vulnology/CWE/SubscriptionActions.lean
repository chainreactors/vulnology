import Vulnology.Theories.Material
import Vulnology.CWE.SubscriptionTrace
import Vulnology.CWE.CWE837SingleUniqueAction
import Vulnology.Theories.CheckedAssessment

namespace CWE.Subscription.Actions

structure Requirement where
  once : Bool
  unique : Bool
  deriving Lean.FromJson

def performed (e : Observation) (actor : Nat) : Nat :=
  e.events.countP (fun s => s.actor == actor && s.accepted)

/-- The occurrence ordinal indexes the chronological subsequence of actual
successful calls by this actor. Equal payloads still occupy separate positions. -/
abbrev model (e : Observation) (p : Requirement) : ActorAction Nat Unit Nat Nat where
  feasible := fun a _ => a = e.actor
  operations := {
    onceOnly := fun _ _ => p.once = true
    performs := fun a _ i => i < performed e a }
  requiresUnique := fun _ _ => p.unique = true
  active := fun a _ choice => a = e.actor ∧ choice ∈ e.choices

private theorem repeated_iff (e : Observation) (p : Requirement) :
    (∃ i, MultipleOperationsInSingleOperationContext (model e p).operations e.actor () i) ↔
      p.once = true ∧ 1 < performed e e.actor := by
  constructor
  · rintro ⟨i, once, hi, j, ne, hj⟩
    change i < performed e e.actor at hi
    change j < performed e e.actor at hj
    exact ⟨once, by omega⟩
  · rintro ⟨once, count⟩
    exact ⟨0, once, Nat.lt_trans Nat.zero_lt_one count, 1, by decide, count⟩

def conflicts (e : Observation) := e.choices.any (fun x => e.choices.any (fun y => x != y))

private theorem choices_iff (e : Observation) (p : Requirement) :
    (model e p).ConflictingChoices e.actor () ↔ p.unique = true ∧ conflicts e = true := by
  simp only [ActorAction.ConflictingChoices, model, true_and, conflicts, List.any_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨unique, x, y, ne, hx, hy⟩
    exact ⟨unique, x, hx, y, hy, ne⟩
  · rintro ⟨unique, x, hx, y, hy, ne⟩
    exact ⟨unique, x, y, ne, hx, hy⟩

def violated (p : Requirement) (e : Observation) : Bool :=
  (p.once && 1 < performed e e.actor) || (p.unique && conflicts e)

theorem correct (p : Requirement) (e : Observation) : violated p e = true ↔
    ImproperEnforcementOfSingleUniqueAction (model e p) e.actor () := by
  change _ ↔ e.actor = e.actor ∧ _
  rw [repeated_iff, choices_iff]
  simp [violated]

def inspect (r source sr rr) (p : Policy Requirement) := Subscription.inspect r source sr rr p.toApproval
def assess (r source sr rr) (p : Policy Requirement) := (inspect r source sr rr p).map (violated p.requirement)

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ImproperEnforcementOfSingleUniqueAction (model e p.requirement) e.actor () :=
  CheckedAssessment.positive_iff _ _ _ (correct _)

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ ImproperEnforcementOfSingleUniqueAction (model e p.requirement) e.actor () :=
  CheckedAssessment.negative_iff _ _ _ (correct _)

theorem error_iff (r source sr rr p reason) : assess r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.Subscription.Actions
