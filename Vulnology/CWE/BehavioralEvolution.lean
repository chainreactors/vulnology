import Vulnology.Theories.BehaviorDifference

namespace CWE.BehavioralEvolution

/-- A transition names comparable before/after deployments of the same entity.
Scenarios include the relevant inputs and state; behavior relations describe
all possible outcomes in that scenario, including failures or absence of a
capability. Unknown observations are not known empty behavior relations.
The partner interacts with the changed scenario, rather than merely appearing
elsewhere in the same product. Knowledge and manageability concern this exact
entity pair, transition, scenario and changed outcome. -/
structure Model (Context : Type u) (Entity : Type v) (Snapshot : Type w)
    (Scenario : Type x) (Outcome : Type y) (Version : Type z) (Environment : Type a) where
  inScope : Context → Prop
  interacts : Context → Entity → Entity → Scenario → Prop
  transitions : Context → Entity → Snapshot → Snapshot → Prop
  version : Entity → Snapshot → Version
  environment : Snapshot → Environment
  behavior : Context → Entity → Snapshot → Scenario → Outcome → Prop
  knows : Context → Entity → Entity → Snapshot → Snapshot → Scenario → Outcome → Prop
  manages : Context → Entity → Entity → Snapshot → Snapshot → Scenario → Outcome → Prop

variable {Context : Type u} {Entity : Type v} {Snapshot : Type w}
  {Scenario : Type x} {Outcome : Type y} {Version : Type z} {Environment : Type a}

def Model.deploymentChanged (m : Model Context Entity Snapshot Scenario Outcome Version Environment)
    (entity : Entity) (before after : Snapshot) : Prop :=
  m.version entity before ≠ m.version entity after ∨ m.environment before ≠ m.environment after

def Model.UnhandledChange (m : Model Context Entity Snapshot Scenario Outcome Version Environment)
    (context : Context) (entity partner : Entity) (before after : Snapshot)
    (scenario : Scenario) (outcome : Outcome) : Prop :=
  m.transitions context entity before after ∧ m.deploymentChanged entity before after ∧
    BehaviorDifference.At (m.behavior context entity before) (m.behavior context entity after) scenario outcome ∧
    (¬ m.knows context entity partner before after scenario outcome ∨
      ¬ m.manages context entity partner before after scenario outcome)

end CWE.BehavioralEvolution
