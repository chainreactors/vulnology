import Vulnology.CWE.CriticalPresentation

namespace VulnologyTests.Proofs.CriticalPresentation

theorem case_451_faithful_critical_presentation : (
open CWE in ∀ {O : Type} {m : CriticalPresentation O} {o}, m.adequate o → ¬ MisrepresentationOfCriticalInformation m o
) :=
@CWE.adequatePresentation_excludes_misrepresentation

theorem case_451_no_possible_concealment_or_misrepresentation : (
open CWE in ∀ {O : Type} {m : CriticalPresentation O} {o}, (∀ facet risk, ¬ m.permits o facet risk) → ¬ MisrepresentationOfCriticalInformation m o
) :=
@CWE.noPresentationRisk_excludes_misrepresentation

end VulnologyTests.Proofs.CriticalPresentation
