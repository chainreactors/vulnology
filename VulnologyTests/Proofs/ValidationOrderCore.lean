import Vulnology.CWE.ValidationOrderCore

namespace VulnologyTests.Proofs.ValidationOrderCore

theorem case_179_identity : (
∀ {R V M : Type} {t : CWE.DataTransformation R V} {s : CWE.ValidationOrder t M} {p : R → V → V → Prop} {r : R}, (∀ x y, p r x y → x = y) → ¬ CWE.EarlyValidation s p r
) :=
@CWE.identityProtection_excludes_earlyValidation

theorem case_179_protection_first : (
∀ {R V M : Type} {t : CWE.DataTransformation R V} {s : CWE.ValidationOrder t M} {p : R → V → V → Prop} {r : R}, s.order.before (s.transformedAt r) (s.checkedAt r) → ¬ CWE.EarlyValidation s p r
) :=
@CWE.protectionFirst_excludes_earlyValidation

end VulnologyTests.Proofs.ValidationOrderCore
