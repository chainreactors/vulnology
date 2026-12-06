import Vulnology.CWE.InformationChoiceReview

namespace VulnologyTests.Proofs.InformationChoiceReview

theorem case_348_reviewed_pair_reflection : (
open CWE.InformationChoice in ∀ q : Pair, q.test = true ↔ q.meaning
) :=
CWE.InformationChoice.Pair.correct

end VulnologyTests.Proofs.InformationChoiceReview
