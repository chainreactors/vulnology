import Vulnology.CWE.ResourceInitializationModel

namespace VulnologyTests.Proofs.ResourceInitializationModel

theorem case_456_to_909_refinement : (
open CWE in ∀ {Resource : Type} {Moment : Type}
  {m : ResourceInitialization Resource Moment} {resource : Resource} {moment : Moment},
  MissingVariableInitialization m resource moment → MissingResourceInitialization m resource moment
) :=
@CWE.missingVariableInitialization_is_same_missingResourceInitialization

theorem case_909_to_665_refinement : (
open CWE in ∀ {Resource : Type}
  {Moment : Type} {m : ResourceInitialization Resource Moment} {resource : Resource} {moment : Moment},
  MissingResourceInitialization m resource moment →
    (m.state resource moment = Option.some InitializationState.uninitialized → m.violatesContract resource moment) →
      ImproperInitialization m resource moment
) :=
@CWE.missingInitialization_implies_improper_when_contract_requires_initialization

end VulnologyTests.Proofs.ResourceInitializationModel
