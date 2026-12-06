import Vulnology.Theories.Material
import Vulnology.CWE.SubscriptionTrace
import Vulnology.CWE.CWE799InteractionFrequency
import Vulnology.Theories.CheckedAssessment

namespace CWE.Subscription.Frequency

inductive Window where | session | recent (now width : Nat)
  deriving Lean.FromJson

inductive Counted where | incoming | performed
  deriving Lean.FromJson

inductive Budget where | unlimited | atMost (limit : Nat)
  deriving Lean.FromJson

structure Requirement where
  window : Window
  counted : Counted
  budget : Budget
  deriving Lean.FromJson

def Budget.maximum : Budget → Option Nat
  | .unlimited => none
  | .atMost n => some n

def selected (p : Requirement) (actor : Nat) (s : Step) : Bool :=
  let kind := match p.counted with | .incoming => true | .performed => s.accepted
  let time := match p.window with
    | .session => true
    | .recent now width => s.moment ≤ now && now < s.moment + width
  s.actor == actor && kind && time

abbrev model (e : Observation) (p : Requirement) : InteractionFrequency Nat Unit Step where
  feasible := fun a _ => a = e.actor
  maximum := fun _ _ => p.budget.maximum
  events := fun _ => e.events
  counts := fun a _ => selected p a

def violated (p : Requirement) (e : Observation) : Bool := match p.budget with
  | .unlimited => false
  | .atMost n => n < (model e p).count e.actor ()

theorem correct (p : Requirement) (e : Observation) : violated p e = true ↔
    ImproperControlOfInteractionFrequency (model e p) e.actor () := by
  cases h : p.budget <;> simp [ImproperControlOfInteractionFrequency, violated, model, h, Budget.maximum]

def inspect (r : Report) (source sr rr : String) (p : Policy Requirement) : Except Error Observation := do
  let e ← Subscription.inspect r source sr rr p.toApproval
  match p.requirement.window with
  | .recent now width =>
    if width == 0 || e.events.any (fun s => now < s.moment) then throw .invalidWindow
  | .session => pure ()
  return e

def assess (r source sr rr) (p : Policy Requirement) := (inspect r source sr rr p).map (violated p.requirement)

theorem positive_iff (r source sr rr p) : assess r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ImproperControlOfInteractionFrequency (model e p.requirement) e.actor () :=
  CheckedAssessment.positive_iff _ _ _ (correct _)

theorem negative_iff (r source sr rr p) : assess r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ ImproperControlOfInteractionFrequency (model e p.requirement) e.actor () :=
  CheckedAssessment.negative_iff _ _ _ (correct _)

theorem error_iff (r source sr rr p reason) : assess r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.Subscription.Frequency
