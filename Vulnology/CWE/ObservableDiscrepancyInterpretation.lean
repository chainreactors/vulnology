import Vulnology.CWE.ObservableDiscrepancyCore
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.Theories.CheckedInput
import Vulnology.CWE.ObservableDiscrepancyRuntime

/-! Information recovery is an explicit binary counterfactual experiment: the
host approves these two complete worlds as the alternatives, with the same
public information. The decoder distinguishes them only when their actual
projected observations differ. It never substitutes a denied response for a
pair, infers a full arbitrary secret, or treats unavailable views as evidence. -/
namespace CWE.ObservableDiscrepancyRuntime

def decode (first second : Observation) (leftFact rightFact : Information)
    (observed : Observation) : Option Information :=
  if first = second then none
  else if observed = first then some leftFact
  else if observed = second then some rightFact else none

def publicView (prepared : Prepared) (completed : Completed) (side : Side) : Input × Bool × Option Nat :=
  let ready := prepared.world side
  (ready.world.input, (completed.trace side).result,
    if prepared.policy.hideIdentity then none else some ready.world.product)

def contrast (focus : Focus) (left right : ReadyWorld) : Prop :=
  match focus with
  | .account => left.world.product = right.world.product
  | .product => left.world.accounts = right.world.accounts

/-- Only this explicitly requested actor obtains the approved channel view.
Closed false capabilities mean known unavailability, not unknown evidence. -/
def observe (prepared : Prepared) (completed : Completed) (channel : Channel)
    (actor : Nat) (side : Side) : Option Observation :=
  if actor = prepared.actor ∧ allowed prepared.policy channel = true then
    some (view channel (completed.trace side)) else none

def model (catalog : Catalog) (request : Request) (prepared : Prepared) (completed : Completed)
    (_actual : evaluate catalog request = .done prepared completed) (channel : Channel) :
    ObservableDifference Side Information Nat Observation where
  content := {
    inScope := fun _ => True
    produced := fun side observation => observation = view channel (completed.trace side)
    contains := fun observation information =>
      decode (view channel completed.left) (view channel completed.right)
        (fact prepared.focus prepared.left) (fact prepared.focus prepared.right) observation = some information
    sensitive := fun information => prepared.policy.sensitive = true ∧
      (information = fact prepared.focus prepared.left ∨ information = fact prepared.focus prepared.right) }
  observation := observe prepared completed channel
  intendedSame := fun actor left right => actor = prepared.actor ∧ prepared.policy.requiresSame = true ∧
    publicView prepared completed left = publicView prepared completed right ∧
    contrast prepared.focus (prepared.world left) (prepared.world right)
  fact := fun side => fact prepared.focus (prepared.world side)
  authorization := fun actor information =>
    if actor = prepared.actor then
      if information = fact prepared.focus prepared.left then some prepared.leftAuthorization
      else if information = fact prepared.focus prepared.right then some prepared.rightAuthorization else none
    else none

def responseModel (catalog request prepared completed)
    (actual : evaluate catalog request = .done prepared completed) : ResponseDifference Side Information Nat Observation where
  difference := model catalog request prepared completed actual .response
  incomingRequest := fun _ => True
  actualResponse := fun side => some (.response (completed.trace side).responses)
  outsideControlSphere := fun actor _ => actor = prepared.actor ∧ prepared.policy.outsideSphere = true
  internalInformation := fun information => match information with | .account _ => True | .product _ => False

/-- Behavioral and internal component channels are distinct projections. A
response or a duration is not accepted as a behavioral execution artifact. -/
def behaviorModel (catalog request prepared completed)
    (actual : evaluate catalog request = .done prepared completed) (channel : Channel) :
    BehavioralDifference Side Information Nat Observation where
  difference := model catalog request prepared completed actual channel
  actualBehavior := fun side => match channel with
    | .behavior | .internal => some (view channel (completed.trace side))
    | .response | .timing => none
  internalOrEquivalentProductInformation := fun left right =>
    match prepared.focus with
    | .account => True
    | .product => (prepared.world left).world.accounts = (prepared.world right).world.accounts

def internalModel (catalog request prepared completed)
    (actual : evaluate catalog request = .done prepared completed) :
    InternalBehaviorDifference Side Information Nat Observation Component Bool where
  behavior := behaviorModel catalog request prepared completed actual .internal
  components := fun side => (completed.trace side).components
  combinedResult := fun side => (completed.trace side).result
  combine := combine
  separateView := fun components => .internal (components.map Component.phase)

def productModel (catalog request prepared completed)
    (actual : evaluate catalog request = .done prepared completed) :
    EquivalentProductDifference Side Information Nat Observation ProductImplementation where
  behavior := behaviorModel catalog request prepared completed actual .behavior
  product := fun side => ⟨(prepared.world side).world.product, (prepared.world side).program⟩
  equivalentFunctionality := fun left right => ∀ (world : World),
    (run ⟨world, left.program⟩).result = (run ⟨world, right.program⟩).result
  identityInformation := fun product => .product product.identity
  mustHideIdentity := fun actor _ => actor = prepared.actor ∧ prepared.policy.hideIdentity = true

def timingModel (catalog request prepared completed)
    (actual : evaluate catalog request = .done prepared completed) : TimingDifference Side Information Nat Observation where
  difference := model catalog request prepared completed actual .timing
  completed := fun _ => True
  elapsed := fun side => .timing (completed.trace side).tick
  securityRelevant := fun information => prepared.policy.securityRelevant = true ∧
    (information = fact prepared.focus prepared.left ∨ information = fact prepared.focus prepared.right)

end CWE.ObservableDiscrepancyRuntime
