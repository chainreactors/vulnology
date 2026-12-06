import VulnologyExamples.TypedComparisonExamples
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.TypedComparisonExamples__ComparisonModel

theorem case_1024_nonsecurity_comparison_does_not_establish_697 : (
open CWE CWE.TypedComparisonProtocol CWE.TypedComparisonExamples in
  let m := model .direct { textInteger with securityRelevant := false } (primitive textInteger.left textInteger.right) rfl
  ComparisonOfIncompatibleTypes m () ∧ ¬ IncorrectComparison m.comparison ()
) :=
open CWE.TypedComparisonExamples in ⟨nonsecurity_still_1024, fun bad => Bool.noConfusion bad.1⟩

end VulnologyTests.Proofs.TypedComparisonExamples__ComparisonModel
