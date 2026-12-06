import Vulnology.CWE.PerformedValidation

namespace VulnologyTests.Proofs.PerformedValidation

theorem performed_validation_iff : (
open CWE in ∀ {I : Type} {v : InputValidation I} {check : I → Bool}, v.site = ValidationSite.performed check → ∀ i, ImproperInputValidation v i ↔ ¬ (check i = true ↔ v.property i)
) :=
@CWE.InputValidation.performed_iff

end VulnologyTests.Proofs.PerformedValidation
