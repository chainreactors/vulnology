import Vulnology.CWE.NulRepresentationTerminology

namespace VulnologyTests.Proofs.NulRepresentationTerminology

theorem case_626_unrelated_to_off_by_one : (
open CWE CWE.NulRepresentation in ∀ bound, NullByteInteractionError changed.model () ∧ ¬ OffByOne (BoundCalculation.observed bound bound none) ()
) :=
CWE.NulRepresentation.correct_bound

end VulnologyTests.Proofs.NulRepresentationTerminology
