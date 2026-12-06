import Vulnology.CWE.CredentialEnvironmentSelection

namespace VulnologyTests.Proofs.CredentialEnvironmentSelection

theorem case_798_to_344_same_credential_binding_across_deployments : (
open CWE CWE.HardCodedCredential in ∀ {O D C B : Type} {m : HardCodedCredential O D C} {binding : O → B}
      {variation : D → D → EnvironmentValueUse.Variation} {first second : O},
    UseOfHardCodedCredentials m first →
    binding second = binding first →
    (∃ value, m.use.Used second value) →
    (∀ site value, binding site = binding first → m.use.Used site value →
      m.use.credential site = m.use.credential first) →
    m.use.deployment first ≠ m.use.deployment second →
    variation (m.use.deployment first) (m.use.deployment second) ≠ .stable →
    UseOfInvariantValueInDynamicallyChangingContext (m.selection binding (binding first) variation)
) :=
@CWE.HardCodedCredential.embeddedBindingAcrossDeployments

theorem case_798_and_344_two_deployments_use_embedded_value : (
open CWE CWE.HardCodedCredential CWE.HardCodedCredential.Examples in UseOfHardCodedCredentials (source 5) .first ∧
      UseOfInvariantValueInDynamicallyChangingContext (comparison 5 true .required)
) :=
@CWE.HardCodedCredential.Examples.invariant

theorem case_798_third_deployment_selects_another_value : (
open CWE CWE.HardCodedCredential CWE.HardCodedCredential.Examples in UseOfHardCodedCredentials (source 9) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 9 true .required)
) :=
@CWE.HardCodedCredential.Examples.thirdValue

theorem case_798_second_deployment_uses_another_binding : (
open CWE CWE.HardCodedCredential CWE.HardCodedCredential.Examples in UseOfHardCodedCredentials (source 5) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 5 false .permitted)
) :=
@CWE.HardCodedCredential.Examples.otherBinding

theorem case_798_credential_has_no_variation_policy : (
open CWE CWE.HardCodedCredential CWE.HardCodedCredential.Examples in UseOfHardCodedCredentials (source 5) .first ∧
      ¬ UseOfInvariantValueInDynamicallyChangingContext (comparison 5 true .stable)
) :=
@CWE.HardCodedCredential.Examples.stablePolicy

end VulnologyTests.Proofs.CredentialEnvironmentSelection
