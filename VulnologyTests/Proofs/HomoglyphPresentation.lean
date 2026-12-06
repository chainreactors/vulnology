import Vulnology.CWE.HomoglyphPresentation

namespace VulnologyTests.Proofs.HomoglyphPresentation

theorem case_1007_critical_obscuring : (
open CWE in ∀ {O G M : Type} (m : HomoglyphDisplay O G M) (p : CriticalPresentation O) {o a b}, InsufficientVisualDistinctionOfHomoglyphs m o a b → (m.presented o a → p.ui o) → p.critical o → (p.adequate o → m.distinguishesEasily o a b) → (m.mayReadAs o a b → p.permits o .information .obscured) → MisrepresentationOfCriticalInformation p o
) :=
by intro O G M m p o a b weak ui critical proper risk; exact CWE.HomoglyphDisplay.obscured_critical_field m p weak ui critical proper risk

theorem case_1007_noncritical_field : (
open CWE in ∃ (m : HomoglyphDisplay Unit Bool Bool) (p : CriticalPresentation Unit), InsufficientVisualDistinctionOfHomoglyphs m () false true ∧ ¬ MisrepresentationOfCriticalInformation p ()
) :=
CWE.HomoglyphDisplay.noncritical_display

end VulnologyTests.Proofs.HomoglyphPresentation
