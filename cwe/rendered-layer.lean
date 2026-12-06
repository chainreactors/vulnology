namespace CWE

inductive RenderedSurface where | frame | layer
  deriving DecidableEq

structure LayerOwner (Application Domain : Type) where
  application : Application
  domain : Domain
  deriving DecidableEq

/-- An occurrence fixes a web application's rendered frame or UI layer and its
owner. A browser origin alone cannot distinguish applications sharing a host. -/
structure LayerRestriction (Occurrence Application Domain : Type) where
  surface : Occurrence → RenderedSurface
  web : Occurrence → Prop
  product : Occurrence → LayerOwner Application Domain
  owner : Occurrence → LayerOwner Application Domain
  admitted : Occurrence → Prop
  permitted : Occurrence → Prop

def ImproperRestrictionOfRenderedUILayersOrFrames {O A D : Type} (m : LayerRestriction O A D) (o : O) : Prop :=
  m.web o ∧ m.owner o ≠ m.product o ∧ m.admitted o ∧ ¬ m.permitted o

namespace LayerRestriction

structure Observation where
  surface : RenderedSurface
  product : LayerOwner String String
  owner : LayerOwner String String
  rendered : Bool
  approved : Bool

def Observation.model (e : Observation) : LayerRestriction Unit String String where
  surface _ := e.surface
  web _ := True
  product _ := e.product
  owner _ := e.owner
  admitted _ := e.rendered = true
  permitted _ := e.approved = true

abbrev Observation.violation (e : Observation) := ImproperRestrictionOfRenderedUILayersOrFrames e.model ()

instance (e : Observation) : Decidable e.violation := by
  unfold Observation.violation ImproperRestrictionOfRenderedUILayersOrFrames Observation.model
  infer_instance

end LayerRestriction
end CWE
