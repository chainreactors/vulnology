import Vulnology.CWE.CWE1085CommentedOutCodeVolume
import Vulnology.CWE.RuleAssessmentProperties

namespace VulnologyTests.Proofs.CWE1085CommentedOutCodeVolume__RuleAssessmentProperties

theorem case_1085_to_1078_approved_convention : (
open CWE in ∀ {C S Finding Failure : Type} [DecidableEq C] [DecidableEq S] (a : Conventions.Assessment (CommentedOutCode.Inventory C S) Finding Failure)
    (inspected : Conventions.InspectedRule a) (limit : CommentedOutCode.Standard C),
  a.kind = .sourceCode → inspected.rule.facet.isStyle = true →
  (inspected.sites = [] → limit.callable = a.artifact.callable → a.artifact.volume ≤ limit.maxLines) →
  InvokableWithExcessiveCommentedOutCode limit a.artifact → InappropriateSourceCodeStyle a
) :=
open CWE in fun a inspected limit sourceKind facet clean weak => inspected.style sourceKind facet (fun empty => by
  have conforming := clean empty
  exact (Nat.not_lt_of_ge (conforming weak.1)) weak.2)

end VulnologyTests.Proofs.CWE1085CommentedOutCodeVolume__RuleAssessmentProperties
