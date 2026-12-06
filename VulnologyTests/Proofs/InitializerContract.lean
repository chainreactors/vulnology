import Vulnology.CWE.InitializerContract

namespace VulnologyTests.Proofs.InitializerContract

theorem initializer_1419_contract : (
open CWE in ∀ (m : InitializationAttempt Nat Nat Nat) (i : Nat → InitializerInput Nat String Nat) (p : InitializerInput Nat String Nat → Prop) (a t : Nat), m.initialization.history.inScope (i a).site t → m.attempts a (i a).site t → (p (i a) ∧ IncorrectResourceInitialization m a ↔ p (i a) ∧ m.violatesContract a)
) :=
open CWE in fun m i p a _ => InitializerInput.incorrect_iff m i p a

theorem case_1051_1419_contract : (
open CWE in ∀ (m : InitializationAttempt Nat Nat Nat) (i : Nat → InitializerInput Nat String Nat) (role : Nat → String → Prop) (a t : Nat), m.initialization.history.inScope (i a).site t → m.attempts a (i a).site t → (InitializationWithHardCodedNetworkResourceConfigurationData (i a) role ∧ IncorrectResourceInitialization m a ↔ InitializationWithHardCodedNetworkResourceConfigurationData (i a) role ∧ m.violatesContract a)
) :=
open CWE in fun m i role a _ => InitializerInput.network_contract_iff m i role a

theorem case_1052_1419_contract : (
open CWE in ∀ (m : InitializationAttempt Nat Nat Nat) (i : Nat → InitializerInput Nat String Nat) (a t : Nat), m.initialization.history.inScope (i a).site t → m.attempts a (i a).site t → (ExcessiveUseOfHardCodedLiteralsInInitialization (i a) ∧ IncorrectResourceInitialization m a ↔ ExcessiveUseOfHardCodedLiteralsInInitialization (i a) ∧ m.violatesContract a)
) :=
open CWE in fun m i a _ => InitializerInput.literal_contract_iff m i a

theorem case_1051_conforming_initialization : (
open CWE in ∀ {R T A V S : Type} (m : InitializationAttempt R T A) (inputs : A → InitializerInput R V S) (role : R → V → Prop) (a : A), InitializationWithHardCodedNetworkResourceConfigurationData (inputs a) role → ¬ m.violatesContract a → ¬ IncorrectResourceInitialization m a
) :=
fun _ _ _ _ _ conforms wrong => conforms wrong.1

theorem case_1052_conforming_initialization : (
open CWE in ∀ {R T A V S : Type} (m : InitializationAttempt R T A) (inputs : A → InitializerInput R V S) (a : A), ExcessiveUseOfHardCodedLiteralsInInitialization (inputs a) → ¬ m.violatesContract a → ¬ IncorrectResourceInitialization m a
) :=
fun _ _ _ _ conforms wrong => conforms wrong.1

end VulnologyTests.Proofs.InitializerContract
