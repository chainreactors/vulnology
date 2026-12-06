import Vulnology.Mod.SourceConventions

namespace CWE.Conventions

/-- A source style rule can report any number of misplaced definitions or
other offending sites after inspection. Independent policy selects the rule. -/
def reportedStyleRule (name : String) (sites : Artifact → List Site) : Rule Artifact Site Empty :=
  reportedRule name .otherStyle sites

theorem reported_sites_imply_sourceStyle (a : Assessment Artifact Site Empty) (name : String)
    (sites : Artifact → List Site) (source : a.kind = .sourceCode)
    (approved : reportedStyleRule name sites ∈ a.approved) (found : sites a.artifact ≠ []) :
    InappropriateSourceCodeStyle a := by
  refine ⟨source, reportedStyleRule name sites, approved, rfl, ?_⟩
  exact (reportedRule_violated_iff _ _ _ _).mpr found

end CWE.Conventions
