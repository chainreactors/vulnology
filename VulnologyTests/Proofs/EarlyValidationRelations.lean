import Vulnology.CWE.EarlyValidationRelations

namespace VulnologyTests.Proofs.EarlyValidationRelations

theorem case_179_product_order_parent : (
open CWE in ∀ {R V M : Type} {t : DataTransformation R V} (s : ValidationOrder t M) {p : R → V → V → Prop} {r : R}, EarlyValidation s p r → IncorrectBehaviorOrder s.behaviors
) :=
@CWE.ValidationOrder.early_implies_incorrectBehaviorOrder

theorem case_179_invalid_output_parent : (
open CWE in ∀ {R V M : Type} {t : DataTransformation R V} (s : ValidationOrder t M) {p : R → V → V → Prop} {r : R}, EarlyValidation s p r → s.validation.site.check r = some true → ¬ t.required r (t.output r) → ImproperInputValidation s.outputValidation r
) :=
@CWE.ValidationOrder.early_accepted_invalid_output

end VulnologyTests.Proofs.EarlyValidationRelations
