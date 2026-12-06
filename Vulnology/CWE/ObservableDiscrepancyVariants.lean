import Vulnology.CWE.InformationExposure
import Vulnology.CWE.ObservableDiscrepancy

/-! Channel-specific event contracts and explicit taxonomy bridges. Response,
other behavior, separately observable internal components, equivalent products
and actual elapsed time have distinct prerequisites. Timing's official wording
requires an actor and security relevance; unauthorized access is added only in
the bridge to 203. No time/response label establishes an executed event. -/
namespace CWE

structure ResponseDifference (Run Information Actor Response : Type) where
  difference : ObservableDifference Run Information Actor Response
  incomingRequest : Run → Prop
  actualResponse : Run → Option Response
  outsideControlSphere : Actor → Run → Prop
  internalInformation : Information → Prop

abbrev ObservableResponseDiscrepancy (m : ResponseDifference Run Information Actor Response) : Prop :=
  ∃ actor left right first second, m.difference.Pair actor left right ∧
    m.difference.Unauthorized actor left right ∧ m.incomingRequest left ∧ m.incomingRequest right ∧
    m.outsideControlSphere actor left ∧ m.outsideControlSphere actor right ∧
    m.internalInformation (m.difference.fact left) ∧ m.internalInformation (m.difference.fact right) ∧
    m.difference.observation actor left = some first ∧ m.actualResponse left = some first ∧
    m.difference.observation actor right = some second ∧ m.actualResponse right = some second

structure BehavioralDifference (Run Information Actor Behavior : Type) where
  difference : ObservableDifference Run Information Actor Behavior
  actualBehavior : Run → Option Behavior
  internalOrEquivalentProductInformation : Run → Run → Prop

abbrev ObservableBehavioralDiscrepancy (m : BehavioralDifference Run Information Actor Behavior) : Prop :=
  ∃ actor left right first second, m.difference.Pair actor left right ∧
    m.difference.Unauthorized actor left right ∧ m.internalOrEquivalentProductInformation left right ∧
    m.difference.observation actor left = some first ∧ m.actualBehavior left = some first ∧
    m.difference.observation actor right = some second ∧ m.actualBehavior right = some second

structure InternalBehaviorDifference (Run Information Actor Behavior Component Result : Type) where
  behavior : BehavioralDifference Run Information Actor Behavior
  components : Run → List Component
  combinedResult : Run → Result
  combine : List Component → Result
  separateView : List Component → Behavior

/-- One branch may stop before a second operation. Requiring both branches to
contain multiple components would exclude the official early-login example. -/
abbrev ObservableInternalBehavioralDiscrepancy
    (m : InternalBehaviorDifference Run Information Actor Behavior Component Result) : Prop :=
  ∃ actor left right first second, m.behavior.difference.Pair actor left right ∧
    m.behavior.difference.Unauthorized actor left right ∧
    m.behavior.internalOrEquivalentProductInformation left right ∧
    (2 ≤ (m.components left).length ∨ 2 ≤ (m.components right).length) ∧
    m.combine (m.components left) = m.combinedResult left ∧
    m.combine (m.components right) = m.combinedResult right ∧
    m.behavior.difference.observation actor left = some first ∧
    m.behavior.actualBehavior left = some first ∧ first = m.separateView (m.components left) ∧
    m.behavior.difference.observation actor right = some second ∧
    m.behavior.actualBehavior right = some second ∧ second = m.separateView (m.components right)

structure EquivalentProductDifference (Run Information Actor Behavior Product : Type) where
  behavior : BehavioralDifference Run Information Actor Behavior
  product : Run → Product
  equivalentFunctionality : Product → Product → Prop
  identityInformation : Product → Information
  mustHideIdentity : Actor → Product → Prop

abbrev ObservableEquivalentProductDiscrepancy
    (m : EquivalentProductDifference Run Information Actor Behavior Product) : Prop :=
  ∃ actor left right first second, m.behavior.difference.Pair actor left right ∧
    m.behavior.difference.Unauthorized actor left right ∧
    m.behavior.internalOrEquivalentProductInformation left right ∧
    m.product left ≠ m.product right ∧ m.equivalentFunctionality (m.product left) (m.product right) ∧
    m.mustHideIdentity actor (m.product left) ∧ m.mustHideIdentity actor (m.product right) ∧
    m.behavior.difference.fact left = m.identityInformation (m.product left) ∧
    m.behavior.difference.fact right = m.identityInformation (m.product right) ∧
    m.behavior.difference.observation actor left = some first ∧ m.behavior.actualBehavior left = some first ∧
    m.behavior.difference.observation actor right = some second ∧ m.behavior.actualBehavior right = some second

structure TimingDifference (Run Information Actor Time : Type) where
  difference : ObservableDifference Run Information Actor Time
  completed : Run → Prop
  elapsed : Run → Time
  securityRelevant : Information → Prop

abbrev ObservableTimingDiscrepancy (m : TimingDifference Run Information Actor Time) : Prop :=
  ∃ actor left right, m.difference.Pair actor left right ∧ m.completed left ∧ m.completed right ∧
    m.securityRelevant (m.difference.fact left) ∧ m.securityRelevant (m.difference.fact right) ∧
    m.difference.observation actor left = some (m.elapsed left) ∧
    m.difference.observation actor right = some (m.elapsed right) ∧ m.elapsed left ≠ m.elapsed right

theorem response_discrepancy_is_discrepancy
    {m : ResponseDifference Run Information Actor Response}
    (h : ObservableResponseDiscrepancy m) : ObservableDiscrepancy m.difference := by
  rcases h with ⟨actor, left, right, _, _, pair, unauthorized, _⟩
  exact ⟨actor, left, right, pair, unauthorized⟩

theorem behavioral_discrepancy_is_discrepancy
    {m : BehavioralDifference Run Information Actor Behavior}
    (h : ObservableBehavioralDiscrepancy m) : ObservableDiscrepancy m.difference := by
  rcases h with ⟨actor, left, right, _, _, pair, unauthorized, _⟩
  exact ⟨actor, left, right, pair, unauthorized⟩

theorem internal_discrepancy_is_behavioral
    {m : InternalBehaviorDifference Run Information Actor Behavior Component Result}
    (h : ObservableInternalBehavioralDiscrepancy m) : ObservableBehavioralDiscrepancy m.behavior := by
  rcases h with ⟨actor, left, right, first, second, pair, unauthorized, kind, _, _, _, firstActual, firstBehavior, _, secondActual, secondBehavior, _⟩
  exact ⟨actor, left, right, first, second, pair, unauthorized, kind, firstActual, firstBehavior, secondActual, secondBehavior⟩

theorem equivalent_product_discrepancy_is_behavioral
    {m : EquivalentProductDifference Run Information Actor Behavior Product}
    (h : ObservableEquivalentProductDiscrepancy m) : ObservableBehavioralDiscrepancy m.behavior := by
  rcases h with ⟨actor, left, right, first, second, pair, unauthorized, kind, _, _, _, _, _, _, firstActual, firstBehavior, secondActual, secondBehavior⟩
  exact ⟨actor, left, right, first, second, pair, unauthorized, kind, firstActual, firstBehavior, secondActual, secondBehavior⟩

theorem unauthorized_timing_discrepancy_is_discrepancy
    {m : TimingDifference Run Information Actor Time}
    (h : ObservableTimingDiscrepancy m)
    (unauthorized : ∀ actor left right, m.difference.Pair actor left right →
      m.difference.Unauthorized actor left right) : ObservableDiscrepancy m.difference := by
  rcases h with ⟨actor, left, right, pair, _⟩
  exact ⟨actor, left, right, pair, unauthorized actor left right pair⟩

end CWE
