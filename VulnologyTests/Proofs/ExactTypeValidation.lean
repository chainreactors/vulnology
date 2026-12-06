import Vulnology.CWE.ExactTypeValidation

namespace VulnologyTests.Proofs.ExactTypeValidation

theorem case_1287_exact_nominal_type : (
open CWE CWE.TypeValidation in ∀ {T : Type} [DecidableEq T] (e : ExactCheck T), e.wrong = true ↔ ImproperTypeValidation e.model ()
) :=
@CWE.TypeValidation.ExactCheck.wrong_iff

end VulnologyTests.Proofs.ExactTypeValidation
