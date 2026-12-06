import VulnologyExamples.PrivateVariableExposureExamples

namespace VulnologyTests.Proofs.PrivateVariableExposureExamples

theorem private_variable_exposure_internal_only : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in AccessToCriticalPrivateVariableViaPublicMethod read.model read.Critical 1 2 ∧ ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (7, false)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in And.intro read_critical (internal_only _)

theorem private_variable_exposure_wrong_sphere : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (7, true)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in observed_denied

theorem private_variable_exposure_different_site : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (9, true)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in different_site

theorem private_variable_exposure_unknown_intent : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in ∀ o, ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed none)) o
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in unknown_policy

theorem case_767_and_668_private_value_provided_at_the_observed_site : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in AccessToCriticalPrivateVariableViaPublicMethod read.model read.Critical 1 2 ∧
  ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (7, true)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in ⟨read_critical, observed_denied⟩

theorem case_767_same_private_value_provided_at_another_site : (
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in AccessToCriticalPrivateVariableViaPublicMethod read.model read.Critical 1 2 ∧
  ¬ ExposureOfResourceToWrongSphere (read.model.exposure (observed (some false))) (9, true)
) :=
open CWE CWE.Encapsulation CWE.Encapsulation.ProvisionExamples in ⟨read_critical, different_site⟩

end VulnologyTests.Proofs.PrivateVariableExposureExamples
