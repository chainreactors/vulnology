import Vulnology.CWE.CWE1107SymbolicConstantPlacement
import Vulnology.CWE.ReportedStyleRule

namespace CWE.ConstantPlacement

variable {Site Value Symbol Location : Type} [DecidableEq Symbol]

/-- The style rule reports the misplaced definition's location. -/
def styleRule (centralized isolated : Location → Bool) :
    Conventions.Rule (ConstantPlacement Site Value Symbol Location) Location Empty :=
  Conventions.reportedStyleRule "symbolic-constant-placement" fun p =>
    if InsufficientIsolationOfSymbolicConstantDefinitions p centralized isolated then p.definition.toList.map Prod.snd else []

theorem implies_sourceStyle
    (a : Conventions.Assessment (ConstantPlacement Site Value Symbol Location) Location Empty)
    (centralized isolated : Location → Bool) (source : a.kind = .sourceCode)
    (approved : styleRule centralized isolated ∈ a.approved)
    (misplaced : InsufficientIsolationOfSymbolicConstantDefinitions a.artifact centralized isolated) :
    InappropriateSourceCodeStyle a := by
  obtain ⟨symbol, loc, atSite, _⟩ := (misplaced_iff _ _ _).mp misplaced
  apply Conventions.reported_sites_imply_sourceStyle a _ _ source approved
  simp [misplaced, atSite]

end CWE.ConstantPlacement
