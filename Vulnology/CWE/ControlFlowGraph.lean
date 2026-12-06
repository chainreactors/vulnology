import Vulnology.Theories.CheckedInput
import Vulnology.CWE.CardinalityEvidence
import Vulnology.CWE.CWE1120QuantitativeComplexity

/-! Representation of a finite directed control-flow multigraph. Independently
identified arcs may share endpoints. Components are weak connections: each
block supplies a walk to its representative, ignoring direction, and no arc
crosses representatives. -/
namespace CWE.ControlFlowGraph

structure Arc (ArcId Block : Type) where
  id : ArcId
  origin : Block
  destination : Block

structure ComponentWitness (Block ArcId : Type) where
  representative : Block
  walk : List ArcId

structure Graph (Block ArcId : Type) where
  blocks : List (Block × ComponentWitness Block ArcId)
  arcs : List (Arc ArcId Block)

inductive Error (Block ArcId : Type) where
  | emptyGraph
  | duplicateBlock
  | duplicateArc
  | unknownBlock (block : Block)
  | ambiguousBlock (block : Block)
  | unknownArc (arc : ArcId)
  | ambiguousArc (arc : ArcId)
  | crossedComponents (arc : ArcId)
  | representativeNotRoot (block : Block)
  | disconnectedWalk (block : Block) (arc : ArcId)
  | wrongWalkEnd (block expected observed : Block)
  deriving DecidableEq

variable {Block ArcId : Type} [DecidableEq Block] [DecidableEq ArcId]

def Graph.block (graph : Graph Block ArcId) (block : Block) : Except (Error Block ArcId) (ComponentWitness Block ArcId) :=
  CheckedInput.lookupUnique (.unknownBlock block) (.ambiguousBlock block) block graph.blocks

def Graph.arc (graph : Graph Block ArcId) (id : ArcId) : Except (Error Block ArcId) (Arc ArcId Block) :=
  CheckedInput.lookupUnique (.unknownArc id) (.ambiguousArc id) id (graph.arcs.map fun arc => (arc.id, arc))

def Graph.walkStep (graph : Graph Block ArcId) (current : Block) (id : ArcId) : Except (Error Block ArcId) Block := do
  let edge ← graph.arc id
  if current == edge.origin then return edge.destination
  if current == edge.destination then return edge.origin
  throw (.disconnectedWalk current id)

def Graph.checkComponent (graph : Graph Block ArcId) (block : Block) (witness : ComponentWitness Block ArcId) :
    Except (Error Block ArcId) Unit := do
  let root ← graph.block witness.representative
  if root.representative != witness.representative then
    throw (.representativeNotRoot witness.representative)
  let endpoint ← witness.walk.foldlM graph.walkStep block
  if endpoint != witness.representative then
    throw (.wrongWalkEnd block witness.representative endpoint)

def Graph.checkArc (graph : Graph Block ArcId) (arc : Arc ArcId Block) : Except (Error Block ArcId) Unit := do
  let origin ← graph.block arc.origin
  let destination ← graph.block arc.destination
  if origin.representative != destination.representative then
    throw (.crossedComponents arc.id)

/-- A well-formed graph supplies blocks and exact arc identities. The
partition is verified, rather than accepting a claimed component count. -/
def Graph.componentCount (graph : Graph Block ArcId) : Except (Error Block ArcId) Nat := do
  if graph.blocks.isEmpty then throw .emptyGraph
  if !(decide (CardinalityEvidence.uniqueKeys graph.blocks)) then throw .duplicateBlock
  if !(decide ((graph.arcs.map Arc.id).Nodup)) then throw .duplicateArc
  graph.arcs.forM graph.checkArc
  graph.blocks.forM fun (block, witness) => graph.checkComponent block witness
  return (graph.blocks.filter fun (block, witness) => block == witness.representative).length

def Graph.mccabe (graph : Graph Block ArcId) : Except (Error Block ArcId) Int := do
  let components ← graph.componentCount
  return (graph.arcs.length : Int) - (graph.blocks.length : Int) + 2 * (components : Int)

end CWE.ControlFlowGraph
