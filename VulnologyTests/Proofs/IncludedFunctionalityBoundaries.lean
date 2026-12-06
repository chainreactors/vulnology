import Vulnology.CWE.IncludedFunctionalityBoundaries

namespace VulnologyTests.Proofs.IncludedFunctionalityBoundaries

theorem case_829_confined_import : (
open CWE in open IncludedFunctionalityExamples in InclusionOfFunctionalityFromUntrustedControlSphere use (policy false) ∧ ¬ IncorrectResourceTransferBetweenSpheres confined
) :=
CWE.IncludedFunctionalityExamples.confined_import

theorem case_830_approved_component_source : (
open CWE in open IncludedFunctionalityExamples in InclusionOfWebFunctionalityFromUntrustedSource use embedded ∧ ¬ InclusionOfFunctionalityFromUntrustedControlSphere use (policy true)
) :=
CWE.IncludedFunctionalityExamples.approved_source

end VulnologyTests.Proofs.IncludedFunctionalityBoundaries
