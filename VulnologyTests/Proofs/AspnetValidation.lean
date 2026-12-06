import Vulnology.CWE.AspnetValidation

namespace VulnologyTests.Proofs.AspnetValidation

theorem case_554_meaning : (
open CWE CWE.AspNetValidation in ∀ {I F U : Type} {m : Application I F U} , AspNetMissingInputValidationFramework m ↔ m.aspnet ∧ ¬ m.Uses
) :=
Iff.rfl

theorem case_554_observed_use : (
open CWE CWE.AspNetValidation in ∀ {I F U : Type} {m : Application I F U} {i f call}, m.receives i → m.inputFramework f → m.validation.observed i f (some call) → ¬ AspNetMissingInputValidationFramework m
) :=
CWE.AspNetValidation.observed_use_excludes_missing

theorem case_554_omitted : (
open CWE CWE.AspNetValidation in AspNetMissingInputValidationFramework (⟨true,true,none⟩ : Scenario).application
) :=
(CWE.AspNetValidation.Scenario.missing _).2 (by decide)

theorem case_554_other_platform : (
open CWE CWE.AspNetValidation in ¬ AspNetMissingInputValidationFramework (⟨false,true,none⟩ : Scenario).application
) :=
(not_congr (CWE.AspNetValidation.Scenario.missing _)).2 (by decide)

theorem case_554_to_1173 : (
open CWE CWE.AspNetValidation in ∀ {I F U : Type} {m : Application I F U} {i f provider}, AspNetMissingInputValidationFramework m → m.receives i → m.inputFramework f → m.validation.received i → m.validation.provided i provider f → m.validation.applicable i f → (∃ actual, m.validation.observed i f actual) → ImproperUseOfValidationFramework m.validation i
) :=
CWE.AspNetValidation.missing_to_1173

theorem case_554_no_applicable_framework : (
open CWE CWE.AspNetValidation in ∃ m : Application Unit Unit Bool, AspNetMissingInputValidationFramework m ∧ ¬ ImproperUseOfValidationFramework m.validation ()
) :=
CWE.AspNetValidation.missing_without_applicable_framework

theorem case_1174_meaning : (
open CWE CWE.AspNetValidation in ∀ s : Scenario, AspNetImproperModelValidation s.application () () ↔ s.aspnet = true ∧ s.modelFramework = true ∧ s.actual ≠ some true
) :=
CWE.AspNetValidation.Scenario.improper

theorem case_1174_omitted : (
open CWE CWE.AspNetValidation in AspNetImproperModelValidation (⟨true,true,none⟩ : Scenario).application () ()
) :=
(CWE.AspNetValidation.Scenario.improper _).2 (by decide)

theorem case_1174_proper : (
open CWE CWE.AspNetValidation in ¬ AspNetImproperModelValidation (⟨true,true,some true⟩ : Scenario).application () ()
) :=
(not_congr (CWE.AspNetValidation.Scenario.improper _)).2 (by decide)

theorem case_1174_misuse_with_framework : (
open CWE CWE.AspNetValidation in let s : Scenario := ⟨true,true,some false⟩; AspNetImproperModelValidation s.application () () ∧ ¬ AspNetMissingInputValidationFramework s.application
) :=
CWE.AspNetValidation.misuse_despite_framework_use

theorem case_1174_to_1173 : (
open CWE CWE.AspNetValidation in ∀ {I F U : Type} {m : Application I F U} {i f}, AspNetImproperModelValidation m i f → ImproperUseOfValidationFramework m.validation i
) :=
CWE.AspNetValidation.model_to_1173

theorem case_1174_parent_without_model : (
open CWE CWE.AspNetValidation in let s : Scenario := ⟨true,false,none⟩; ImproperUseOfValidationFramework s.application.validation () ∧ ¬ AspNetImproperModelValidation s.application () ()
) :=
CWE.AspNetValidation.parent_without_model_framework

end VulnologyTests.Proofs.AspnetValidation
