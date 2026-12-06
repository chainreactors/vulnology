import Vulnology.CWE.BehavioralEvolution
import Vulnology.CWE.CWE439BehavioralChange

namespace CWE.BehavioralEvolution

variable {Context : Type u} {Entity : Type v} {Snapshot : Type w}
  {Scenario : Type x} {Outcome : Type y} {Version : Type z} {Environment : Type a}

theorem no_transitions_excludes_change
    {m : Model Context Entity Snapshot Scenario Outcome Version Environment} {context}
    (absent : ∀ entity before after, ¬ m.transitions context entity before after) :
    ¬ BehavioralChangeInNewVersionOrEnvironment m context := by
  rintro ⟨_, entity, _, before, after, _, _, _, _, moved, _⟩
  exact absent entity before after moved

theorem identical_deployments_exclude_change
    {m : Model Context Entity Snapshot Scenario Outcome Version Environment} {context}
    (same : ∀ entity before after, m.transitions context entity before after →
      m.version entity before = m.version entity after ∧ m.environment before = m.environment after) :
    ¬ BehavioralChangeInNewVersionOrEnvironment m context := by
  rintro ⟨_, entity, _, before, after, _, _, _, _, moved, changed, _⟩
  rcases changed with version | environment
  · exact version (same entity before after moved).1
  · exact environment (same entity before after moved).2

theorem equivalent_behavior_excludes_change
    {m : Model Context Entity Snapshot Scenario Outcome Version Environment} {context}
    (same : ∀ entity before after, m.transitions context entity before after →
      ∀ scenario outcome, m.behavior context entity before scenario outcome ↔
        m.behavior context entity after scenario outcome) :
    ¬ BehavioralChangeInNewVersionOrEnvironment m context := by
  rintro ⟨_, entity, _, before, after, scenario, outcome, _, _, moved, _, different, _⟩
  exact BehaviorDifference.equivalent_relations_exclude_difference
    (same entity before after moved) ⟨scenario, outcome, different⟩

theorem known_and_manageable_changes_exclude_439
    {m : Model Context Entity Snapshot Scenario Outcome Version Environment} {context}
    (handled : ∀ entity partner before after scenario outcome,
      m.interacts context entity partner scenario → m.transitions context entity before after →
      m.deploymentChanged entity before after →
      BehaviorDifference.At (m.behavior context entity before) (m.behavior context entity after) scenario outcome →
      m.knows context entity partner before after scenario outcome ∧
        m.manages context entity partner before after scenario outcome) :
    ¬ BehavioralChangeInNewVersionOrEnvironment m context := by
  rintro ⟨_, entity, partner, before, after, scenario, outcome, _, interacting,
    moved, deployment, different, unknown | unmanageable⟩
  · exact unknown (handled entity partner before after scenario outcome interacting moved deployment different).1
  · exact unmanageable (handled entity partner before after scenario outcome interacting moved deployment different).2

end CWE.BehavioralEvolution
