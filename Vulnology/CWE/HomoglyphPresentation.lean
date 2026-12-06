import Vulnology.CWE.HomoglyphDisplay
import Vulnology.CWE.CriticalPresentation

namespace CWE.HomoglyphDisplay

variable {O G M : Type}

/-- Both profiles concern the same reader, field and occurrence. Criticality
and the enabled obscuring of that information are independent of resemblance. -/
theorem obscured_critical_field (m : HomoglyphDisplay O G M) (p : CriticalPresentation O)
    {o a b} (weak : InsufficientVisualDistinctionOfHomoglyphs m o a b)
    (ui : m.presented o a → p.ui o) (critical : p.critical o)
    (adequacy : p.adequate o → m.distinguishesEasily o a b)
    (obscured : m.mayReadAs o a b → p.permits o .information .obscured) :
    MisrepresentationOfCriticalInformation p o :=
  ⟨ui weak.1, critical, fun adequate => weak.2.2.2.2.2.1 (adequacy adequate),
    .information, .obscured, obscured weak.2.2.2.2.2.2⟩

theorem noncritical_display :
    ∃ (m : HomoglyphDisplay Unit Bool Bool) (p : CriticalPresentation Unit),
      InsufficientVisualDistinctionOfHomoglyphs m () false true ∧ ¬ MisrepresentationOfCriticalInformation p () := by
  refine ⟨⟨fun _ _ => True, fun _ _ => True, fun _ => id, fun _ _ _ => True,
    fun _ _ _ => False, fun _ _ _ => True⟩,
    ⟨fun _ => True, fun _ => False, fun _ => False, fun _ _ _ => True⟩,
    ⟨trivial, trivial, by decide, by decide, trivial, id, trivial⟩, fun h => h.2.1⟩

end CWE.HomoglyphDisplay
