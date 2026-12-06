import Vulnology.CWE.CWE1109VariablePurposes
import Vulnology.CWE.ReportedStyleRule

namespace CWE.VariablePurposes

variable {Element Binding TaskId Datum : Type} [DecidableEq TaskId] [DecidableEq Datum]

def styleRule : Conventions.Rule (Inventory Element Binding TaskId Datum) Binding Empty :=
  Conventions.reportedStyleRule "variable-purposes" fun i => if i.check then [i.binding] else []

theorem implies_sourceStyle (a : Conventions.Assessment (Inventory Element Binding TaskId Datum) Binding Empty)
    (source : a.kind = .sourceCode) (approved : styleRule ∈ a.approved)
    (multiple : UseOfSameVariableForMultiplePurposes a.artifact.model a.artifact.element a.artifact.binding) :
    InappropriateSourceCodeStyle a := by
  apply Conventions.reported_sites_imply_sourceStyle a _ _ source approved
  simp [a.artifact.correct.mpr multiple]

end CWE.VariablePurposes
