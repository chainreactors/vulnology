import Vulnology.CWE.BehavioralChangeRelations

namespace VulnologyTests.Proofs.BehavioralChangeRelations

theorem case_439_to_435_refinement : (
open CWE in ∀
  {Context : Type} {Entity : Type} {Snapshot : Type} {Scenario : Type} {Outcome : Type}
  {Version : Type} {Environment : Type} {IntegratedBehavior : Type}
  {m : BehavioralEvolution.Model Context Entity Snapshot Scenario Outcome Version Environment}
  {integration : ComponentInteraction Context Entity IntegratedBehavior} {context : Context},
  (m.inScope context → integration.inScope context) →
    (∀ (entity partner : Entity) (scenario : Scenario),
        m.interacts context entity partner scenario →
          integration.integrates context entity partner ∧
            integration.independentlyCorrect context entity ∧ integration.independentlyCorrect context partner) →
      (∀ (entity partner : Entity) (before after : Snapshot) (scenario : Scenario) (outcome : Outcome),
          m.interacts context entity partner scenario →
            m.UnhandledChange context entity partner before after scenario outcome →
              ∃ behavior,
                integration.produces context entity partner behavior ∧
                  ¬integration.correct context entity partner behavior) →
        BehavioralChangeInNewVersionOrEnvironment m context → ImproperInteraction integration context
) :=
@CWE.BehavioralEvolution.change_establishes_improper_interaction_when_causes_incorrect_integration

end VulnologyTests.Proofs.BehavioralChangeRelations
