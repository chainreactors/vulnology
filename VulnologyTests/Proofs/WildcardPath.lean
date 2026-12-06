import Vulnology.CWE.WildcardPath

namespace VulnologyTests.Proofs.WildcardPath

theorem wildcard_bypass : (
open CWE CWE.WildcardExamples in WildcardPathInput vulnerable "records*"
) :=
CWE.WildcardExamples.wildcard_reaches_protected

theorem wildcard_multiple_targets : (
open CWE CWE.WildcardExamples in vulnerable.reference.resolves "records*" "records*" 1 ∧ vulnerable.reference.resolves "records*" "records*" 0 ∧ (1 : Nat) ≠ 0
) :=
CWE.WildcardExamples.expansion_is_not_single_target

theorem wildcard_protected_literal_denied : (
CWE.WildcardExamples.spellingGate "records-secret" = false
) :=
CWE.WildcardExamples.protected_literal_is_denied

theorem wildcard_raw_check_incorrect : (
open CWE CWE.WildcardExamples in ImproperInputValidation vulnerable.validation "records*"
) :=
CWE.WildcardExamples.raw_gate_is_incorrect

theorem wildcard_first_only_bypass : (
open CWE CWE.WildcardExamples in WildcardPathInput (input true (firstOnlyGate true)) "records*"
) :=
CWE.WildcardExamples.first_result_check_is_insufficient

theorem wildcard_first_safe_rest_unsafe : (
open CWE CWE.WildcardExamples in firstOnlyGate true "records*" = true ∧ ¬ allIntended (expand true "records*")
) :=
CWE.WildcardExamples.first_result_can_be_safe

theorem wildcard_literal_safe : (
open CWE CWE.WildcardExamples in ∀ request, ¬ WildcardPathInput (input false spellingGate) request
) :=
CWE.WildcardExamples.literal_asterisk_is_not_wildcard

theorem wildcard_public_safe : (
open CWE CWE.WildcardExamples in ¬ WildcardPathInput vulnerable "public*"
) :=
CWE.WildcardExamples.harmless_public_expansion

theorem wildcard_property_all_results : (
open CWE CWE.WildcardExamples in ∀ enabled gate request, (input enabled gate).validation.property request ↔ allIntended (expand enabled request)
) :=
by intro enabled gate request; exact CWE.WildcardExamples.required_property_iff

theorem wildcard_guarded_all : (
open CWE CWE.WildcardExamples in ∀ enabled request, ¬ WildcardPathInput (guarded enabled) request
) :=
CWE.WildcardExamples.guarded_all_patterns_safe

theorem wildcard_guarded_output : (
open CWE CWE.WildcardExamples in ∀ enabled name targets, select enabled name = some targets → allIntended targets
) :=
by intro enabled name targets delivered; exact CWE.WildcardExamples.select_returns_all_intended delivered

theorem wildcard_rejects_mixed : (
CWE.WildcardExamples.select true "records*" = none
) :=
CWE.WildcardExamples.mixed_expansion_rejected

theorem wildcard_allows_public : (
CWE.WildcardExamples.select true "public*" = some [1]
) :=
CWE.WildcardExamples.public_expansion_allowed

theorem wildcard_allows_empty : (
CWE.WildcardExamples.select true "missing*" = some []
) :=
CWE.WildcardExamples.empty_expansion_allowed

theorem wildcard_allows_literal : (
CWE.WildcardExamples.select false "records*" = some [2]
) :=
CWE.WildcardExamples.literal_asterisk_allowed

theorem wildcard_wrong_source : (
open CWE CWE.WildcardExamples in ¬ vulnerable.applied "public*" asterisk "public*" 1
) :=
CWE.WildcardExamples.source_is_original_pattern

theorem case_56_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (fun fragment => fragment.value = ['*']) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → WildcardPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_56_no_read_without_41 : (
open CWE CWE.WildcardExamples in WildcardPathInput vulnerable "records*" ∧ (∀ p : PathEquivalence _ _, p.reference = vulnerable.reference → ¬ PathEquivalenceDisclosure p "records*")
) :=
open CWE CWE.WildcardExamples in by
  refine ⟨CWE.WildcardExamples.wildcard_reaches_protected, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

end VulnologyTests.Proofs.WildcardPath
