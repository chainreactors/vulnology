import Vulnology.CWE.StrutsFormBoundaries

namespace VulnologyTests.Proofs.StrutsFormBoundaries

theorem case_102_without_694 : (
open CWE CWE.Struts.Examples in StrutsDuplicateValidationForms forms true ∧ ¬ UseOfMultipleResourcesWithDuplicateIdentifier identifiers ()
) :=
⟨CWE.Struts.Examples.duplicate, CWE.Struts.Examples.noUniqueDuty⟩

theorem case_102_without_1173 : (
open CWE CWE.Struts.Examples in StrutsDuplicateValidationForms forms true ∧ ¬ ImproperUseOfValidationFramework properFramework ()
) :=
⟨CWE.Struts.Examples.duplicate, CWE.Struts.Examples.properUse⟩

theorem case_102_without_20 : (
open CWE CWE.Struts.Examples in StrutsDuplicateValidationForms forms true ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.duplicate, CWE.Struts.Examples.validInput⟩

theorem case_105_without_1173 : (
open CWE CWE.Struts.Examples in StrutsFormFieldWithoutValidator bean false ∧ ¬ ImproperUseOfValidationFramework properFramework ()
) :=
⟨CWE.Struts.Examples.unchecked, CWE.Struts.Examples.properUse⟩

theorem case_105_without_20 : (
open CWE CWE.Struts.Examples in StrutsFormFieldWithoutValidator bean false ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.unchecked, CWE.Struts.Examples.validInput⟩

theorem case_107_without_561 : (
open CWE CWE.Struts.Examples in StrutsUnusedValidationForm second uses ∧ ¬ DeadCode registration second.site
) :=
⟨CWE.Struts.Examples.unused, CWE.Struts.Examples.registered⟩

theorem case_107_without_20 : (
open CWE CWE.Struts.Examples in StrutsUnusedValidationForm second uses ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.unused, CWE.Struts.Examples.validInput⟩

theorem case_108_without_1173 : (
open CWE CWE.Struts.Examples in StrutsUnvalidatedActionForm absent ∧ ¬ ImproperUseOfValidationFramework properFramework ()
) :=
⟨CWE.Struts.Examples.missingForm, CWE.Struts.Examples.properUse⟩

theorem case_108_without_20 : (
open CWE CWE.Struts.Examples in StrutsUnvalidatedActionForm absent ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.missingForm, CWE.Struts.Examples.validInput⟩

theorem case_109_without_1173 : (
open CWE CWE.Struts.Examples in StrutsValidatorTurnedOff gate ∧ ¬ ImproperUseOfValidationFramework properFramework ()
) :=
⟨CWE.Struts.Examples.disabled, CWE.Struts.Examples.properUse⟩

theorem case_109_without_20 : (
open CWE CWE.Struts.Examples in StrutsValidatorTurnedOff gate ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.disabled, CWE.Struts.Examples.validInput⟩

theorem case_110_without_1164 : (
open CWE CWE.Struts.Examples in StrutsValidatorWithoutFormField bean active true ∧ ¬ IrrelevantCode diagnostic ()
) :=
⟨CWE.Struts.Examples.orphan, CWE.Struts.Examples.essential⟩

theorem case_110_without_20 : (
open CWE CWE.Struts.Examples in StrutsValidatorWithoutFormField bean active true ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.Examples.orphan, CWE.Struts.Examples.validInput⟩

end VulnologyTests.Proofs.StrutsFormBoundaries
