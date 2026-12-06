import Vulnology.CWE.InitializerLiteralProperties

namespace VulnologyTests.Proofs.InitializerLiteralProperties

theorem case_1052_exceptions : (
open CWE in ∀ i : InitializerInput Nat String Nat, (i.simpleInteger = true ∨ i.staticConstantElement = true) → ¬ ExcessiveUseOfHardCodedLiteralsInInitialization i
) :=
open CWE in InitializerInput.exceptions

theorem case_1051_1052_independent : (
open CWE in (∃ (i : InitializerInput Nat String Nat) (role : Nat → String → Prop), InitializationWithHardCodedNetworkResourceConfigurationData i role ∧ ¬ ExcessiveUseOfHardCodedLiteralsInInitialization i) ∧ (∃ (i : InitializerInput Nat String Nat) (role : Nat → String → Prop), ExcessiveUseOfHardCodedLiteralsInInitialization i ∧ ¬ InitializationWithHardCodedNetworkResourceConfigurationData i role)
) :=
open CWE in ⟨⟨_, _, InitializerInput.fixed_named_network⟩, ⟨_, _, InitializerInput.nonnetwork_literal⟩⟩

end VulnologyTests.Proofs.InitializerLiteralProperties
