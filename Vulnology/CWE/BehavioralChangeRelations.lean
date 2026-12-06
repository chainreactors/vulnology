import Vulnology.CWE.BehavioralChange
import Vulnology.CWE.InteractionWeaknesses

namespace CWE.BehavioralEvolution

variable {Context : Type u} {Entity : Type v} {Snapshot : Type w}
  {Scenario : Type x} {Outcome : Type y} {Version : Type z} {Environment : Type a}
  {IntegratedBehavior : Type b}

/-- The catalogue parent requires independently conforming entities and an
incorrect behavior caused by their integration. Neither premise is inferred
from version labels, a local behavior change, or an uninformed partner. -/
theorem change_establishes_improper_interaction_when_causes_incorrect_integration
    {m : Model Context Entity Snapshot Scenario Outcome Version Environment}
    {integration : ComponentInteraction Context Entity IntegratedBehavior} {context}
    (scope : m.inScope context → integration.inScope context)
    (related : ∀ entity partner scenario, m.interacts context entity partner scenario →
      integration.integrates context entity partner ∧
        integration.independentlyCorrect context entity ∧ integration.independentlyCorrect context partner)
    (causal : ∀ entity partner before after scenario outcome,
      m.interacts context entity partner scenario →
      m.UnhandledChange context entity partner before after scenario outcome →
      ∃ behavior, integration.produces context entity partner behavior ∧
        ¬ integration.correct context entity partner behavior)
    (changed : BehavioralChangeInNewVersionOrEnvironment m context) :
    ImproperInteraction integration context := by
  rcases changed with ⟨inside, entity, partner, before, after, scenario, outcome, distinct, interacting, change⟩
  rcases related entity partner scenario interacting with ⟨integrated, first, second⟩
  rcases causal entity partner before after scenario outcome interacting change with ⟨behavior, produced, incorrect⟩
  exact ⟨scope inside, entity, partner, behavior, distinct, integrated, first, second, produced, incorrect⟩

end CWE.BehavioralEvolution
