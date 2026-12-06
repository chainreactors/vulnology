import Vulnology.CWE.ParserModelCoverage
import Vulnology.CWE.ParserInteractionInterpretation
import Vulnology.CWE.ParserDifferentialAdmissionProperties

namespace CWE.ParserModelActions

open ParserDifferentialInput ParserDifferentialRuntime ParserInteractionRuntime
open ParserModelCoverage

abbrev Action := List Cell × View

/-- Capability on a possible input of the same admitted parser configuration.
This reuses the real dispatch/action path and excludes pre-parse abort. -/
def Possible (program : Program) (known : Known) (action : Action) : Prop :=
  program ≠ .abortBefore ∧ ∃ observation,
    (runPair program { known with input := action.1 } ⟨[], []⟩).2 =
      .completed { known with input := action.1 } observation ∧
    ParserInteractionRuntime.action { known with input := action.1 } observation = some action.2

def model (program : Program) (topology : Topology) (known : Known) :
    EndpointModelActions Unit Key Key Algorithm Aspect Action where
  toEndpointModel := ParserModelCoverage.model program topology known
  omissionMayCause _ product endpoint algorithm aspect action :=
    product = known.leftKey ∧ endpoint = known.rightKey ∧ algorithm = known.left.algorithm ∧
    action.1 = aspect.1 ∧ action.2 = project known.field (parse algorithm aspect.1) ∧
    Possible program known action
  correct _ _ _ action := action.2 = project known.field (parse known.right.algorithm action.1)

theorem checked_action_matches_endpoint (known action)
    (possible : Possible .checked known action) :
    action.2 = project known.field (parse known.right.algorithm action.1) := by
  rcases possible with ⟨_, observation, completed, sent⟩
  have bound : observation.actual = some (receipts { known with input := action.1 }) := by
    dsimp only [runPair] at completed
    cases completed
    rfl
  rw [ParserInteractionInterpretation.action_from_bound_receipts _ _ bound] at sent
  have dispatched : observation.dispatched = true := by
    cases h : observation.dispatched <;> simp_all
  have predicted : action.2 = ParserInteractionInterpretation.leftView { known with input := action.1 } := by
    have same : some (ParserInteractionInterpretation.leftView { known with input := action.1 }) = some action.2 := by
      simpa [dispatched] using sent
    exact (Option.some.inj same).symm
  exact predicted.trans (ParserDifferentialInterpretation.checked_dispatch_requires_agreement
    _ _ _ _ completed dispatched)

theorem checked_excludes_potential_incorrect_actions (topology known) :
    ¬ IncompleteEndpointModelMayCauseIncorrectAction (model .checked topology known) () := by
  apply correct_model_based_actions_exclude_potential_error
  rintro product endpoint algorithm aspect action ⟨_, _, _, _, _, possible⟩
  exact checked_action_matches_endpoint _ _ possible

theorem unchecked_can_send_its_model_prediction (known : Known) (input : List Cell) :
    Possible .unchecked known (input, project known.field (parse known.left.algorithm input)) := by
  refine ⟨by decide, ⟨some (receipts { known with input := input }),
    agrees { known with input := input } (receipts { known with input := input }), true, none⟩, rfl, rfl⟩

theorem possible_action_has_source_execution (environment input request known program action machine)
    (admitted : admit environment (some input) request = .ok known)
    (possible : Possible program known action) :
    ∃ observation,
      (evaluate program environment (some action.1) machine request).2 =
        .completed { known with input := action.1 } observation ∧
      ParserInteractionRuntime.action { known with input := action.1 } observation = some action.2 := by
  rcases possible with ⟨used, observation, completed, sent⟩
  have replaced := admission_preserves_metadata_for_other_inputs environment input request known action.1 admitted
  refine ⟨observation, ?_, sent⟩
  cases program <;> simp_all [evaluate, runPair]

theorem unchecked_incomplete_model_can_act_incorrectly (topology known)
    (incomplete : IncompleteEndpointModel (ParserModelCoverage.model .unchecked topology known) ()) :
    IncompleteEndpointModelMayCauseIncorrectAction (model .unchecked topology known) () := by
  rcases incomplete with ⟨bound, product, endpoint, algorithm, aspect, omission⟩
  obtain ⟨role, left, right, distinct, between, target, used, actual, missing⟩ := omission
  rcases used with ⟨rfl, rfl, rfl, _⟩
  refine ⟨bound, known.leftKey, known.rightKey, known.left.algorithm, aspect,
    (aspect.1, project known.field (parse known.left.algorithm aspect.1)),
    ⟨role, left, right, distinct, between, target, ⟨rfl, rfl, rfl, by decide⟩, actual, missing⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, unchecked_can_send_its_model_prediction _ _⟩, ?_⟩
  intro correct
  exact missing (actual.2.trans correct.symm)

end CWE.ParserModelActions
