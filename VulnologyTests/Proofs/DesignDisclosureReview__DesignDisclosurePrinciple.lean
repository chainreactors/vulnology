import Vulnology.CWE.DesignDisclosureReview
import Vulnology.CWE.DesignDisclosurePrinciple

namespace VulnologyTests.Proofs.DesignDisclosureReview__DesignDisclosurePrinciple

theorem case_656_principle_scope : (
open CWE CWE.DesignDisclosure in RelianceOnSecurityThroughObscurity (Examples.equipped.model Examples.specimen) Examples.initial () .specimen .algorithm ∧ ¬ SecureDesign.underPrinciple (principle (fun _ : Unit => false) (fun _ => Examples.specimen (Examples.initial.disclose .algorithm))) ()
) :=
by refine ⟨CWE.DesignDisclosure.Examples.relies,?_⟩; rw [CWE.DesignDisclosure.review_iff]; decide

end VulnologyTests.Proofs.DesignDisclosureReview__DesignDisclosurePrinciple
