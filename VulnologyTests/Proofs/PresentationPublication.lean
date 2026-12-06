import Vulnology.CWE.PresentationPublication

namespace VulnologyTests.Proofs.PresentationPublication

theorem case_451_published_presentation_contract : (
open CWE in ∀ {O S : Type} {m : CriticalPresentation O} {o} (p : SpecifiedBehavior.PublishedModel O Unit Unit O S) (s : S), MisrepresentationOfCriticalInformation m o → p.behavior s = m.behavior → p.published o s → IncorrectProvisionOfSpecifiedFunctionality p o
) :=
@CWE.CriticalPresentation.published_violation

theorem case_451_no_published_contract : (
open CWE in ∃ (m : CriticalPresentation Unit) (p : SpecifiedBehavior.PublishedModel Unit Unit Unit Unit Unit), MisrepresentationOfCriticalInformation m () ∧ p.behavior () = m.behavior ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality p ()
) :=
@CWE.CriticalPresentation.possible_without_publication

end VulnologyTests.Proofs.PresentationPublication
