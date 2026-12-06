import Vulnology.CWE.EntityBehaviorAvailability

namespace VulnologyTests.Proofs.EntityBehaviorAvailability

theorem case_589_protocol_missing : (
open CWE CWE.EntityBehaviorProtocol in CallToNonUbiquitousAPI (evolutionModel enumerationProgram (enumerationEnvironment .missing) enumerationRequest) platformAPI ()
) :=
CWE.EntityBehaviorProtocol.known_absent

theorem case_589_behavior_only : (
open CWE CWE.EntityBehaviorProtocol in let m := evolutionModel enumerationProgram (enumerationEnvironment .descending) enumerationRequest; UseOfFunctionWithInconsistentImplementations m () ∧ ¬ CallToNonUbiquitousAPI m platformAPI ()
) :=
CWE.EntityBehaviorProtocol.present_but_different

end VulnologyTests.Proofs.EntityBehaviorAvailability
