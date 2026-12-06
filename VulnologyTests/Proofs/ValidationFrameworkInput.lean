import Vulnology.CWE.ValidationFrameworkInput

namespace VulnologyTests.Proofs.ValidationFrameworkInput

theorem case_1173_property_requires_framework : (
open CWE in ∀ {I F U : Type} (m : ValidationFramework.Model I F U) (v : InputValidation I) (i : I), v.Applies i → (∀ f provider actual, m.provided i provider f → m.applicable i f → m.observed i f actual → v.Correct i → ∃ call, actual = some call ∧ m.proper i f call) → ImproperUseOfValidationFramework m i → ImproperInputValidation v i
) :=
by intro I F U m v i applies necessary wrong; exact CWE.ValidationFramework.implies_input applies necessary wrong

theorem case_1173_independent_validation : (
open CWE in ∃ (m : ValidationFramework.Model Unit Unit Unit) (v : InputValidation Unit), ImproperUseOfValidationFramework m () ∧ v.Applies () ∧ ¬ ImproperInputValidation v ()
) :=
CWE.ValidationFramework.other_validator_checks_property

end VulnologyTests.Proofs.ValidationFrameworkInput
