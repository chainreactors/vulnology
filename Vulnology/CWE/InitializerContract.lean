import Vulnology.CWE.CWE1051HardCodedNetworkInitializer
import Vulnology.CWE.CWE1052HardCodedInitializerLiteral
import Vulnology.CWE.InitializationAttemptModel

namespace CWE.InitializerInput

variable {R Moment A V S : Type}

/-- For the same in-scope initialization attempt, a structural property and
CWE-1419 hold together exactly when the independent contract is violated. -/
theorem incorrect_iff (m : InitializationAttempt R Moment A) (input : A → InitializerInput R V S)
    (property : InitializerInput R V S → Prop) (a : A) {t}
    (scope : m.initialization.history.inScope (input a).site t) (ran : m.attempts a (input a).site t) :
    (property (input a) ∧ IncorrectResourceInitialization m a) ↔
      (property (input a) ∧ m.violatesContract a) :=
  and_congr_right' ⟨And.left, fun bad => ⟨bad, (input a).site, t, scope, ran⟩⟩

theorem network_contract_iff (m : InitializationAttempt R Moment A) (input : A → InitializerInput R V S)
    (role : R → V → Prop) (a : A) {t} (scope : m.initialization.history.inScope (input a).site t)
    (ran : m.attempts a (input a).site t) :
    (InitializationWithHardCodedNetworkResourceConfigurationData (input a) role ∧ IncorrectResourceInitialization m a) ↔
      (InitializationWithHardCodedNetworkResourceConfigurationData (input a) role ∧ m.violatesContract a) :=
  incorrect_iff m input (fun i => InitializationWithHardCodedNetworkResourceConfigurationData i role) a scope ran

theorem literal_contract_iff (m : InitializationAttempt R Moment A) (input : A → InitializerInput R V S)
    (a : A) {t} (scope : m.initialization.history.inScope (input a).site t) (ran : m.attempts a (input a).site t) :
    (ExcessiveUseOfHardCodedLiteralsInInitialization (input a) ∧ IncorrectResourceInitialization m a) ↔
      (ExcessiveUseOfHardCodedLiteralsInInitialization (input a) ∧ m.violatesContract a) :=
  incorrect_iff m input ExcessiveUseOfHardCodedLiteralsInInitialization a scope ran

end CWE.InitializerInput
