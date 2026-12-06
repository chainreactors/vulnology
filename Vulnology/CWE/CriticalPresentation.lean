import Vulnology.Theories.Material

namespace CWE

inductive PresentationFacet where | information | origin
  deriving DecidableEq, Lean.FromJson

inductive PresentationRisk where | obscured | spoofed
  deriving DecidableEq, Lean.FromJson

/-- One occurrence identifies a UI, user, critical-information candidate, and actual
presentation together. An occurrence can include an omitted field. The permitted
outcomes are those the representation enables for this user and candidate. -/
structure CriticalPresentation (Occurrence : Type) where
  ui : Occurrence → Prop
  critical : Occurrence → Prop
  adequate : Occurrence → Prop
  permits : Occurrence → PresentationFacet → PresentationRisk → Prop

def MisrepresentationOfCriticalInformation (m : CriticalPresentation O) (o : O) : Prop :=
  m.ui o ∧ m.critical o ∧ ¬ m.adequate o ∧ ∃ facet risk, m.permits o facet risk

theorem adequatePresentation_excludes_misrepresentation {m : CriticalPresentation O} {o : O}
    (adequate : m.adequate o) : ¬ MisrepresentationOfCriticalInformation m o :=
  fun h => h.2.2.1 adequate

theorem noPresentationRisk_excludes_misrepresentation {m : CriticalPresentation O} {o : O}
    (noRisk : ∀ facet risk, ¬ m.permits o facet risk) : ¬ MisrepresentationOfCriticalInformation m o := by
  rintro ⟨_, _, _, facet, risk, h⟩
  exact noRisk facet risk h

end CWE
