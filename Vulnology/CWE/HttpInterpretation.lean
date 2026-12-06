import Vulnology.Theories.Material
import Vulnology.CWE.InteractionWeaknesses

namespace CWE.HTTPInterpretation

inductive Direction where | request | response deriving DecidableEq, Lean.FromJson

/-- The path identifies the product's intermediary role and the ultimate
recipient in this direction. A destination interpretation may be established
independently when the intermediary refuses to forward a particular input. -/
structure Route (Context Entity Wire : Type) where
  client : Entity
  intermediary : Entity
  server : Entity
  direction : Direction
  onPath : Context → Entity → Entity → Entity → Wire → Prop
  exceptional : Context → Direction → Wire → Prop

def Route.origin (r : Route C E W) := match r.direction with | .request => r.client | .response => r.server
def Route.destination (r : Route C E W) := match r.direction with | .request => r.server | .response => r.client

def Route.applies (r : Route C E W) (c : C) (wire : W) :=
  r.client ≠ r.server ∧ r.intermediary ≠ r.origin ∧ r.intermediary ≠ r.destination ∧
  r.onPath c r.origin r.intermediary r.destination wire ∧ r.exceptional c r.direction wire

end CWE.HTTPInterpretation

namespace CWE

def InconsistentInterpretationOfHTTPMessages (r : HTTPInterpretation.Route C E W)
    (i : InterpretingInteraction C E B W V) (c : C) (wire : W) :=
  r.applies c wire ∧ i.inScope c ∧ i.integrates c r.intermediary r.destination ∧
  ∃ a b, i.interprets c r.intermediary wire a ∧ i.interprets c r.destination wire b ∧ a ≠ b

namespace HTTPInterpretation

theorem to_436 {r : Route C E W} {i : InterpretingInteraction C E B W V} {c wire}
    (bad : InconsistentInterpretationOfHTTPMessages r i c wire)
    (effect : ∀ a b, i.interprets c r.intermediary wire a → i.interprets c r.destination wire b → a ≠ b →
      ∃ op, i.produces c r.intermediary r.destination op ∧
        i.actsOnPerception c r.intermediary r.destination wire a b op ∧ ¬ i.correct c r.intermediary r.destination op) :
    InterpretationConflict i c := by
  obtain ⟨route,scope,integrates,a,b,first,last,ne⟩ := bad
  obtain ⟨op,produced,used,wrong⟩ := effect a b first last ne
  exact ⟨scope,r.intermediary,r.destination,wire,a,b,op,route.2.2.1,integrates,first,last,ne,produced,used,wrong⟩

inductive Node where | client | intermediary | server deriving DecidableEq

/-- Both views concern the same wire occurrence. None denotes missing evidence.
A recorded refusal can itself be a value of V. -/
structure Pair (V : Type) where
  direction : Direction
  onPath : Bool
  exceptional : Bool
  first : Option V
  last : Option V

def Pair.route (p : Pair V) : Route Unit Node Unit :=
  ⟨.client,.intermediary,.server,p.direction,fun _ _ _ _ _ => p.onPath = true,fun _ _ _ => p.exceptional = true⟩

/-- Only these two observations are fixed. Actions, causal use and correctness
of the integration remain independent in the supplied extension. -/
def Pair.bind (p : Pair V) (extra : InterpretingInteraction Unit Node B Unit V) :
    InterpretingInteraction Unit Node B Unit V :=
  {extra with
    inScope := fun _ => True
    integrates := fun _ a b => a = Node.intermediary ∧ b = p.route.destination
    interprets := fun _ n _ value => (n = Node.intermediary ∧ p.first = some value) ∨
      (n = p.route.destination ∧ p.last = some value)}

def Pair.agrees (p : Pair V) := p.first.isSome = true ∧ p.first = p.last

def Pair.weakness (p : Pair V) := p.onPath = true ∧ p.exceptional = true ∧
  p.first.isSome = true ∧ p.last.isSome = true ∧ p.first ≠ p.last

instance [DecidableEq V] (p : Pair V) : Decidable p.weakness := by unfold Pair.weakness; infer_instance
instance [DecidableEq V] (p : Pair V) : Decidable p.agrees := by unfold Pair.agrees; infer_instance

theorem Pair.ordinary_excludes {p : Pair V} (ordinary : p.exceptional = false) : ¬ p.weakness :=
  fun bad => Bool.noConfusion (ordinary.symm.trans bad.2.1)

theorem Pair.agreement_excludes {p : Pair V} (same : p.agrees) : ¬ p.weakness :=
  fun bad => bad.2.2.2.2 same.2

theorem Pair.weakness_iff (p : Pair V) (extra : InterpretingInteraction Unit Node B Unit V) :
    InconsistentInterpretationOfHTTPMessages p.route (p.bind extra) () () ↔ p.weakness := by
  cases p with
  | mk direction path exceptional first last =>
    cases direction <;> cases first <;> cases last <;>
      simp [InconsistentInterpretationOfHTTPMessages,Route.applies,Route.origin,Route.destination,route,bind,weakness,and_assoc]

/-- A destination-only message needs a member of the recipient's sequence
absent from the intermediary's. A difference in another field supplies none. -/
def destinationOnly {Message : Type} (first last : List Message) := ∃ m ∈ last, m ∉ first

end HTTPInterpretation
end CWE
