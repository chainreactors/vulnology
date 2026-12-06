import Vulnology.CWE.EndpointModel

namespace CWE

variable {Context : Type u} {Product : Type v} {Endpoint : Type w}
  {Model : Type x} {Aspect : Type y} {Action : Type z}

/-- CWE-437's root condition is an incomplete model used between endpoints.
An incorrect action is a possible consequence, not a required observed event. -/
def IncompleteEndpointModel (m : EndpointModel Context Product Endpoint Model Aspect) (context : Context) : Prop :=
  m.inScope context ∧ ∃ product endpoint model aspect, m.Omission context product endpoint model aspect

def IncompleteEndpointModelMayCauseIncorrectAction
    (m : EndpointModelActions Context Product Endpoint Model Aspect Action) (context : Context) : Prop :=
  m.inScope context ∧ ∃ product endpoint model aspect action,
    m.toEndpointModel.Omission context product endpoint model aspect ∧
    m.omissionMayCause context product endpoint model aspect action ∧
    ¬ m.correct context product endpoint action

theorem potential_model_error_requires_incomplete_model
    {m : EndpointModelActions Context Product Endpoint Model Aspect Action} {context}
    (potential : IncompleteEndpointModelMayCauseIncorrectAction m context) :
    IncompleteEndpointModel m.toEndpointModel context := by
  rcases potential with ⟨scope, product, endpoint, model, aspect, _, omission, _⟩
  exact ⟨scope, product, endpoint, model, aspect, omission⟩

theorem complete_used_models_exclude_437
    {m : EndpointModel Context Product Endpoint Model Aspect} {context}
    (complete : ∀ product endpoint model aspect, m.uses context product endpoint model →
      m.exhibits context endpoint aspect → m.represents context product endpoint model aspect) :
    ¬ IncompleteEndpointModel m context := by
  rintro ⟨_, product, endpoint, model, aspect, _, _, _, _, _, _, used, actual, missing⟩
  exact missing (complete product endpoint model aspect used actual)

theorem no_used_model_excludes_437
    {m : EndpointModel Context Product Endpoint Model Aspect} {context}
    (unused : ∀ product endpoint model, ¬ m.uses context product endpoint model) :
    ¬ IncompleteEndpointModel m context := by
  rintro ⟨_, product, endpoint, model, _, _, _, _, _, _, _, used, _⟩
  exact unused product endpoint model used

theorem correct_model_based_actions_exclude_potential_error
    {m : EndpointModelActions Context Product Endpoint Model Aspect Action} {context}
    (correct : ∀ product endpoint model aspect action,
      m.omissionMayCause context product endpoint model aspect action → m.correct context product endpoint action) :
    ¬ IncompleteEndpointModelMayCauseIncorrectAction m context := by
  rintro ⟨_, product, endpoint, model, aspect, action, _, caused, incorrect⟩
  exact incorrect (correct product endpoint model aspect action caused)

end CWE
