import Vulnology.Mod.InputListProtection
import Vulnology.CWE.ComparisonModel

namespace VulnologyTests.Proofs.InputListProtection__ComparisonModel

theorem case_183_to_697_list_comparison_admits_unsafe_input : (
open CWE in ∀ {I K : Type} (list : InputListProtection I K) (comparison : Comparison I K Bool) input,
  comparison.securityRelevant input → comparison.left input = list.project input →
  (list.Listed input → comparison.right input ∈ list.entries ∧ comparison.Performed input true) →
  (∀ key, key ∈ list.entries → comparison.correct input (list.project input) key true → list.validation.property input) →
  PermissiveAllowlist list input → IncorrectComparison comparison input
) :=
by
  intro I K list comparison input relevant left matched safe bad
  obtain ⟨listed, performed⟩ := matched bad.2.2.1
  refine ⟨relevant, true, performed, fun correct => bad.2.2.2 ?_⟩
  rw [left] at correct
  exact safe _ listed correct

theorem case_183_permissive_list_can_compare_keys_correctly : (
open CWE CWE.ListProtectionExamples in
  let compareKeys : Comparison Nat Nat Bool :=
    ⟨fun _ => True, fun _ => True, permissive.project, fun _ => 10,
     fun i => some (decide (permissive.project i = 10)), fun _ => True,
     fun _ left right result => result = decide (left = right)⟩
  PermissiveAllowlist permissive 10 ∧ ¬ IncorrectComparison compareKeys 10
) :=
open CWE CWE.ListProtectionExamples in
  ⟨unsafe_explicitly_allowed, completeComparisons_exclude_incorrectComparison
    (fun _ performed => (Option.some.inj performed.2.2).symm)⟩

end VulnologyTests.Proofs.InputListProtection__ComparisonModel
