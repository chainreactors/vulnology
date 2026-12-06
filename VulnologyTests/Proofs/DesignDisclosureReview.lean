import Vulnology.CWE.DesignDisclosureReview

namespace VulnologyTests.Proofs.DesignDisclosureReview

theorem case_656_independent_control : (
open CWE CWE.DesignDisclosure in RelianceOnSecurityThroughObscurity (Examples.equipped.model Examples.specimen) Examples.initial () .specimen .algorithm ∧ ¬ ProtectionMechanismFailure (Examples.equipped.model Examples.specimen).protection (Examples.initial.disclose .algorithm) ()
) :=
⟨CWE.DesignDisclosure.Examples.relies,CWE.DesignDisclosure.Examples.independent_covers⟩

end VulnologyTests.Proofs.DesignDisclosureReview
