import Vulnology.CWE.PathSpelling

namespace VulnologyTests.Proofs.PathSpelling

theorem spelling_trailing_slash : (
open CWE CWE.PathSpellingExamples in TrailingSlashPathInput (vulnerable false) "protected/secret/"
) :=
CWE.PathSpellingExamples.trailing_slash_bypass

theorem spelling_multiple_leading_slash : (
open CWE CWE.PathSpellingExamples in MultipleLeadingSlashPathInput (vulnerable false) "//sandbox/protected/secret"
) :=
CWE.PathSpellingExamples.leading_slashes_bypass

theorem spelling_multiple_internal_slash : (
open CWE CWE.PathSpellingExamples in MultipleInternalSlashPathInput (vulnerable false) "protected//secret"
) :=
CWE.PathSpellingExamples.internal_slashes_bypass

theorem spelling_multiple_trailing_slash : (
open CWE CWE.PathSpellingExamples in MultipleTrailingSlashPathInput (vulnerable false) "protected/secret//"
) :=
CWE.PathSpellingExamples.trailing_slashes_bypass

theorem spelling_multiple_internal_backslash : (
open CWE CWE.PathSpellingExamples in MultipleInternalBackslashPathInput (vulnerable true) "protected\\\\secret"
) :=
CWE.PathSpellingExamples.internal_backslashes_bypass

theorem spelling_trailing_backslash : (
open CWE CWE.PathSpellingExamples in TrailingBackslashPathInput (vulnerable true) "protected\\secret\\"
) :=
CWE.PathSpellingExamples.trailing_backslash_bypass

theorem spelling_single_dot_directory : (
open CWE CWE.PathSpellingExamples in SingleDotDirectoryPathInput (vulnerable false) "protected/./secret"
) :=
CWE.PathSpellingExamples.dot_directory_bypass

theorem spelling_multiple_trailing_lifts : (
open CWE CWE.PathSpellingExamples in TrailingSlashPathInput (vulnerable false) "protected/secret//"
) :=
CWE.multipleTrailingSlash_implies_trailingSlash CWE.PathSpellingExamples.trailing_slashes_bypass

theorem spelling_property_invalid : (
open CWE CWE.PathSpellingExamples in ¬ (vulnerable false).validation.property "protected/secret/"
) :=
CWE.pathSpellingFailure_excludes_required_property CWE.PathSpellingExamples.trailing_slash_bypass

theorem spelling_guarded_all : (
open CWE CWE.PathSpellingExamples in ∀ backslashes input form, ¬ (guarded backslashes).Failure form input
) :=
CWE.PathSpellingExamples.guarded_all_forms_safe

theorem spelling_guarded_check_correct : (
open CWE CWE.PathSpellingExamples in ∀ backslashes input, (guarded backslashes).validation.Correct input
) :=
by intro backslashes input; exact CWE.PathSpellingExamples.checked_correctly backslashes true input

theorem spelling_ignored_correct_rejection : (
open CWE CWE.PathSpellingExamples in TrailingSlashPathInput (ignored false) "protected/secret/"
) :=
CWE.PathSpellingExamples.ignored_rejection_bypasses

theorem spelling_ignored_check_correct : (
open CWE CWE.PathSpellingExamples in ¬ ImproperInputValidation (ignored false).validation "protected/secret/"
) :=
CWE.PathSpellingExamples.ignored_check_itself_is_correct

theorem spelling_no_completed_use : (
open CWE CWE.PathSpellingExamples in ∀ backslashes gate enforced input, ¬ IncorrectlyResolvedReference (model backslashes gate enforced).reference input
) :=
CWE.PathSpellingExamples.no_completed_use_required

theorem spelling_harmless_public : (
open CWE CWE.PathSpellingExamples in ¬ TrailingSlashPathInput (vulnerable false) "public/file/"
) :=
CWE.PathSpellingExamples.harmless_public_path

theorem spelling_unsupported_backslash : (
open CWE CWE.PathSpellingExamples in ¬ (vulnerable false).applied "protected\\\\secret" internalBackslashes "protected\\\\secret" ["secret", "protected", "sandbox"]
) :=
CWE.PathSpellingExamples.unsupported_backslash_is_not_applied

theorem spelling_wrong_source : (
open CWE CWE.PathSpellingExamples in ¬ (vulnerable false).applied "protected/other/" trailingSlash "protected/other/" ["other", "protected", "sandbox"]
) :=
CWE.PathSpellingExamples.different_source_cannot_supply_span

theorem spelling_single_not_multiple : (
open CWE CWE.PathSpellingSyntax in ¬ Leading '/' 2 ⟨[], ['/'], "sandbox/protected/secret".toList⟩
) :=
CWE.PathSpellingExamples.one_slash_is_not_multiple

theorem spelling_guarded_output : (
open CWE CWE.PathSpellingExamples in ∀ backslashes name returned, select backslashes name = some returned → intended returned
) :=
by intro backslashes name returned delivered; exact CWE.PathSpellingExamples.select_returns_intended delivered

theorem spelling_guard_rejects : (
open CWE CWE.PathSpellingExamples in select false "protected/secret/" = none
) :=
CWE.PathSpellingExamples.select_rejects_alias

theorem case_49_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Trailing '/' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → TrailingSlashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_49_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in TrailingSlashPathInput (vulnerable false) "protected/secret/" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable false).reference → ¬ PathEquivalenceDisclosure p "protected/secret/")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.trailing_slash_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_50_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Leading '/' 2) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → MultipleLeadingSlashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_50_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in MultipleLeadingSlashPathInput (vulnerable false) "//sandbox/protected/secret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable false).reference → ¬ PathEquivalenceDisclosure p "//sandbox/protected/secret")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.leading_slashes_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_51_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Internal '/' 2) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → MultipleInternalSlashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_51_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in MultipleInternalSlashPathInput (vulnerable false) "protected//secret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable false).reference → ¬ PathEquivalenceDisclosure p "protected//secret")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.internal_slashes_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_52_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Trailing '/' 2) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → MultipleTrailingSlashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_52_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in MultipleTrailingSlashPathInput (vulnerable false) "protected/secret//" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable false).reference → ¬ PathEquivalenceDisclosure p "protected/secret//")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.trailing_slashes_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_53_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Internal '\\' 2) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → MultipleInternalBackslashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_53_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in MultipleInternalBackslashPathInput (vulnerable true) "protected\\\\secret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable true).reference → ¬ PathEquivalenceDisclosure p "protected\\\\secret")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.internal_backslashes_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_54_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Trailing '\\' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → TrailingBackslashPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_54_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in TrailingBackslashPathInput (vulnerable true) "protected\\secret\\" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable true).reference → ¬ PathEquivalenceDisclosure p "protected\\secret\\")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.trailing_backslash_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_55_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.DotDirectory) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → SingleDotDirectoryPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_55_no_read_without_41 : (
open CWE CWE.PathSpellingExamples in SingleDotDirectoryPathInput (vulnerable false) "protected/./secret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable false).reference → ¬ PathEquivalenceDisclosure p "protected/./secret")
) :=
open CWE CWE.PathSpellingExamples in by
  refine ⟨CWE.PathSpellingExamples.dot_directory_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

end VulnologyTests.Proofs.PathSpelling
