import Vulnology.CWE.CWE1076ExpectedConventions

namespace CWE

/-- Style is an open class of source rules, including project-specific formatting. -/
def InappropriateSourceCodeStyle {Artifact Site Failure : Type}
    (assessment : Conventions.Assessment Artifact Site Failure) : Prop :=
  assessment.violatesStyle (fun _ => true)

instance {Artifact Site Failure : Type} (assessment : Conventions.Assessment Artifact Site Failure) :
    Decidable (InappropriateSourceCodeStyle assessment) := by
  unfold InappropriateSourceCodeStyle
  infer_instance

theorem Conventions.Assessment.styleViolation_implies_sourceStyle
    {a : Conventions.Assessment A S E} {select : Conventions.Facet → Bool}
    (violation : a.violatesStyle select) : InappropriateSourceCodeStyle a := by
  rcases violation with ⟨source, rule, approved, selected, wrong⟩
  exact ⟨source, rule, approved, by simpa using (Bool.and_eq_true_iff.mp selected).1, wrong⟩

theorem sourceStyle_implies_convention
    {a : Conventions.Assessment A S E} (violation : InappropriateSourceCodeStyle a) :
    InsufficientAdherenceToConventions a := by
  rcases violation with ⟨_, rule, approved, _, wrong⟩
  exact ⟨rule, approved, rfl, wrong⟩

end CWE
