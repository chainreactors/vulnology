import Vulnology.CWE.GenerativeInferenceSettings

namespace VulnologyTests.Proofs.GenerativeInferenceSettings

theorem case_1434_meaning : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} {e : Evaluation M P Q} , InsecureGenerativeInferenceSettings e ↔ e.generative e.model ∧ e.relies e.model e.setting ∧ e.High
) :=
Iff.rfl

theorem case_1434_missing_measurement : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} {e : Evaluation M P Q} , e.observed e.model e.setting e.protocol = none → ¬ InsecureGenerativeInferenceSettings e
) :=
CWE.InferenceSettings.missing_measurement

theorem case_1434_missing_limit : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} {e : Evaluation M P Q} , e.ceiling e.protocol = none → ¬ InsecureGenerativeInferenceSettings e
) :=
CWE.InferenceSettings.no_ceiling

theorem case_1434_over_limit : (
open CWE CWE.InferenceSettings in InsecureGenerativeInferenceSettings (⟨true,2,12,1,8⟩ : Assessment).evaluation
) :=
(CWE.InferenceSettings.Assessment.checked _).2 (by decide)

theorem case_1434_at_limit : (
open CWE CWE.InferenceSettings in ¬ InsecureGenerativeInferenceSettings (⟨true,2,12,1,6⟩ : Assessment).evaluation
) :=
(not_congr (CWE.InferenceSettings.Assessment.checked _)).2 (by decide)

theorem case_1434_unused : (
open CWE CWE.InferenceSettings in ¬ InsecureGenerativeInferenceSettings (⟨false,2,12,1,8⟩ : Assessment).evaluation
) :=
(not_congr (CWE.InferenceSettings.Assessment.checked _)).2 (by decide)

theorem case_1434_no_trials : (
open CWE CWE.InferenceSettings in ¬ InsecureGenerativeInferenceSettings (⟨true,0,0,1,8⟩ : Assessment).evaluation
) :=
(not_congr (CWE.InferenceSettings.Assessment.checked _)).2 (by decide)

theorem case_1434_invalid_ratio : (
open CWE CWE.InferenceSettings in ¬ InsecureGenerativeInferenceSettings (⟨true,13,12,1,8⟩ : Assessment).evaluation
) :=
(not_congr (CWE.InferenceSettings.Assessment.checked _)).2 (by decide)

theorem case_1434_to_440 : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} {e : Evaluation M P Q} {required : Prop}, required → InsecureGenerativeInferenceSettings e → ExpectedBehaviorViolation (e.specification required) ()
) :=
CWE.InferenceSettings.to_expected_behavior

theorem case_1434_independent_limit : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} (e : Evaluation M P Q), ¬ ExpectedBehaviorViolation (e.specification False) ()
) :=
CWE.InferenceSettings.separate_evaluation_policy

theorem case_1434_to_665 : (
open CWE CWE.InferenceSettings in ∀ {M P Q : Type} {e : Evaluation M P Q} {T : Type} {t:T} (init : ResourceInitialization M T), init.history.inScope e.model t → init.due e.model t → (∀ actual limit, e.observed e.model e.setting e.protocol = some actual → e.ceiling e.protocol = some limit → limit.lessThan actual → init.violatesContract e.model t) → InsecureGenerativeInferenceSettings e → ImproperInitialization init e.model t
) :=
CWE.InferenceSettings.to_initialization

theorem case_1434_outside_initialization : (
open CWE CWE.InferenceSettings in ∀ {M T : Type} (init : ResourceInitialization M T) {model t}, ¬ init.due model t → ¬ ImproperInitialization init model t
) :=
CWE.InferenceSettings.outside_initialization

end VulnologyTests.Proofs.GenerativeInferenceSettings
