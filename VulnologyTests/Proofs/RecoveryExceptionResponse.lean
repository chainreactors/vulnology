import Vulnology.CWE.RecoveryExceptionResponse

namespace VulnologyTests.Proofs.RecoveryExceptionResponse

theorem case_636_executed_weaker_response : (
open CWE in ∀ {S F R : Type} {d : RecoveryDesign S F R} {handling : ExceptionalConditionHandling S F R} {s e r}, handling.toExceptionalConditions = d.toExceptionalConditions → d.unusual s e → d.selectable s e r → handling.responded s e (some r) → (d.excludedAlternative s e r → ¬ handling.intended s e (some r)) → NotFailingSecurelyAt d s e → ImproperExceptionalConditionHandling handling s
) :=
@CWE.design_failure_with_observed_response

end VulnologyTests.Proofs.RecoveryExceptionResponse
