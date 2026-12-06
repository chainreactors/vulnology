import Vulnology.CWE.UserInterventionAuthorization

namespace VulnologyTests.Proofs.UserInterventionAuthorization

theorem case_356_independent_check : (
open CWE in ∃ (e : HumanAuthorization Nat Unit) (a : Authorization Unit),
      MissingUserInteraction e ∧ a.Applies e.operation ∧ ¬ ImproperAuthorization a e.operation
) :=
CWE.independentCheck_boundary

theorem case_356_human_required_by_authorization : (
open CWE in ∀ {U A : Type} [DecidableEq U] [DecidableEq A] (e : HumanAuthorization U A) (a : Authorization A) (step : Nat), e.proceededAt = some step → a.Applies e.operation → (a.CheckCorrect e.operation → e.prior step = true) → MissingUserInteraction e → ImproperAuthorization a e.operation
) :=
@CWE.missingInteraction_implies_improperAuthorization

end VulnologyTests.Proofs.UserInterventionAuthorization
