import VulnologyExamples.SphereTransferExamples

namespace VulnologyTests.Proofs.SphereTransferExamples

theorem case_669_with_controlled_lifetime : (
open CWE CWE.SphereTransferExamples in IncorrectResourceTransferBetweenSpheres (transfer true false) ∧ ¬ ImproperResourceControl lifetime ()
) :=
CWE.SphereTransferExamples.controlled_lifetime

end VulnologyTests.Proofs.SphereTransferExamples
