import Vulnology.Theories.Material
import Vulnology.CWE.CWE842IncorrectGroupPlacement
import Vulnology.CWE.SubscriptionTrace
import Vulnology.Theories.CheckedInput
import Vulnology.Theories.CheckedAssessment

namespace CWE.Subscription.Groups

/-- An independent deployment review of the group table for this user at the
selected call. A missing review cannot supply an empty set of permitted groups. -/
structure Requirement where
  placer : GroupPlacer
  allowedGroups : List Nat
  productDuty : Bool
  deriving Lean.FromJson

inductive Error where
  | replay (reason : Subscription.Error)
  | missingReview | emptyPrefix | differentUser | invalidPolicy
  deriving DecidableEq

structure Evidence where
  step : Step
  memberships : List Nat
  policy : Requirement

def inspect (r : Report) (source sr rr : String) (p : Policy (Option Requirement)) :
    Except Error Evidence := do
  let review ← CheckedInput.require .missingReview p.requirement
  if review.allowedGroups.any (· > 255) then throw .invalidPolicy
  let observation ← (Subscription.inspect r source sr rr p.toApproval).mapError Error.replay
  let some step := observation.events.getLast? | throw .emptyPrefix
  if step.actor != observation.actor then throw .differentUser
  return ⟨step, observation.choices, review⟩

def Evidence.model (e : Evidence) : GroupPlacement Unit Nat Nat where
  inScope := fun (_, user) => user = e.step.actor
  specified := fun _ who _ => who = e.policy.placer
  performs := fun (_, user) who _ group => user = e.step.actor ∧ who = e.policy.placer ∧
    e.step.accepted = true ∧ group = e.step.choice ∧ group ∈ e.memberships
  conforms := fun _ _ _ group => group ∈ e.policy.allowedGroups

abbrev Evidence.violation (e : Evidence) :=
  PlacementOfUserIntoIncorrectGroup e.model () e.step.actor e.policy.placer e.step.choice

def violated (e : Evidence) : Bool :=
  e.step.accepted && e.memberships.contains e.step.choice && !e.policy.allowedGroups.contains e.step.choice

theorem correct (e : Evidence) : violated e = true ↔ e.violation := by
  simp [violated, Evidence.violation, PlacementOfUserIntoIncorrectGroup, Evidence.model, and_assoc]

abbrev Evidence.management (e : Evidence) := IncorrectUserManagement
  (e.model.productDuties fun _ _ _ => e.policy.productDuty = true) () e.step.actor

theorem management_iff (e : Evidence) : e.management ↔ e.policy.productDuty = true ∧ e.violation := by
  rw [Evidence.management, group_management_iff]
  constructor
  · rintro ⟨who, group, duty, _, selected, placed, outside⟩
    obtain ⟨_, _, accepted, sameGroup, member⟩ := placed
    subst who
    subst group
    exact ⟨duty, rfl, rfl, ⟨rfl, rfl, accepted, rfl, member⟩, outside⟩
  · rintro ⟨duty, wrong⟩
    exact ⟨_, _, duty, wrong⟩

inductive Rule where | placement | management

def Rule.holds : Rule → Evidence → Prop
  | .placement => Evidence.violation
  | .management => Evidence.management

def Rule.check : Rule → Evidence → Bool
  | .placement => violated
  | .management => fun e => e.policy.productDuty && violated e

theorem Rule.correct (rule : Rule) (e : Evidence) : rule.check e = true ↔ rule.holds e := by
  cases rule with
  | placement => exact Groups.correct e
  | management => simp [check, holds, Groups.correct, management_iff]

def assess (rule : Rule) (r source sr rr p) := (inspect r source sr rr p).map rule.check

theorem positive_iff (rule) (r source sr rr p) : assess rule r source sr rr p = .ok true ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ rule.holds e :=
  CheckedAssessment.positive_iff _ _ _ rule.correct

theorem negative_iff (rule) (r source sr rr p) : assess rule r source sr rr p = .ok false ↔
    ∃ e, inspect r source sr rr p = .ok e ∧ ¬ rule.holds e :=
  CheckedAssessment.negative_iff _ _ _ rule.correct

theorem error_iff (rule) (r source sr rr p reason) : assess rule r source sr rr p = .error reason ↔
    inspect r source sr rr p = .error reason := CheckedAssessment.error_iff _ _ _

end CWE.Subscription.Groups
