import Vulnology.CWE.PathCharacters

namespace VulnologyTests.Proofs.PathCharacters

theorem character_trailing_dot : (
open CWE CWE.PathCharacterExamples in TrailingDotPathInput (vulnerable .trailingDot) "protected/secret."
) :=
CWE.PathCharacterExamples.trailing_dot_bypass

theorem character_multiple_trailing_dot : (
open CWE CWE.PathCharacterExamples in MultipleTrailingDotPathInput (vulnerable .trailingDot) "protected/secret...."
) :=
CWE.PathCharacterExamples.trailing_dots_bypass

theorem character_internal_dot : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (vulnerable .internalDot) "protected/se.cret"
) :=
CWE.PathCharacterExamples.internal_dot_bypass

theorem character_multiple_internal_dot : (
open CWE CWE.PathCharacterExamples in MultipleInternalDotPathInput (vulnerable .internalDot) "protected/se...cret"
) :=
CWE.PathCharacterExamples.internal_dots_bypass

theorem character_trailing_space : (
open CWE CWE.PathCharacterExamples in TrailingSpacePathInput (vulnerable .trailingSpace) "protected/secret "
) :=
CWE.PathCharacterExamples.trailing_space_bypass

theorem character_leading_space : (
open CWE CWE.PathCharacterExamples in LeadingSpacePathInput (vulnerable .leadingSpace) " protected/secret"
) :=
CWE.PathCharacterExamples.leading_space_bypass

theorem character_internal_space : (
open CWE CWE.PathCharacterExamples in InternalSpacePathInput (vulnerable .internalSpace) "protected/se cret"
) :=
CWE.PathCharacterExamples.internal_space_bypass

theorem character_trailing_multiple_lifts : (
open CWE CWE.PathCharacterExamples in TrailingDotPathInput (vulnerable .trailingDot) "protected/secret...."
) :=
CWE.multipleTrailingDot_implies_trailingDot CWE.PathCharacterExamples.trailing_dots_bypass

theorem character_internal_multiple_lifts : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (vulnerable .internalDot) "protected/se...cret"
) :=
CWE.multipleInternalDot_implies_internalDot CWE.PathCharacterExamples.internal_dots_bypass

theorem character_guarded_all : (
open CWE CWE.PathCharacterExamples in ∀ mode raw form, ¬ (guarded mode).Failure form raw
) :=
CWE.PathCharacterExamples.guarded_all_forms_safe

theorem character_literal_safe : (
open CWE CWE.PathCharacterExamples in ∀ raw form, ¬ (vulnerable .literal).Failure form raw
) :=
CWE.PathCharacterExamples.literal_characters_are_not_exploits

theorem character_fragment_actually_removed : (
open CWE CWE.PathCharacterExamples in ∀ mode gate raw fragment name target, (model mode gate).applied raw fragment name target → name = String.mk (fragment.before ++ fragment.after) ∧ name ≠ raw
) :=
by intro mode gate raw fragment name target applied; exact CWE.PathCharacterExamples.selected_fragment_is_actually_removed applied

theorem character_wrong_source : (
open CWE CWE.PathCharacterExamples in ¬ (vulnerable .internalDot).applied "protected/other" internalDot "protected/other" ["other", "protected", "sandbox"]
) :=
CWE.PathCharacterExamples.wrong_source_cannot_supply_fragment

theorem character_nbsp_preserved : (
open CWE.PathCharacterExamples in constructed .internalSpace "protected/se cret" = "protected/se cret"
) :=
CWE.PathCharacterExamples.nonbreaking_space_is_preserved

theorem character_other_change_not_selected_dot : (
open CWE CWE.PathCharacterExamples in ¬ (vulnerable .internalSpace).applied "protected/se.cret " ⟨"protected/se".toList, ['.'], "cret ".toList⟩ "protected/se.cret" ["se.cret", "protected", "sandbox"]
) :=
CWE.PathCharacterExamples.other_change_cannot_impersonate_selected_dot

theorem character_one_not_multiple : (
open CWE CWE.PathCharacterExamples in ¬ CWE.PathSpellingSyntax.Internal '.' 2 internalDot
) :=
CWE.PathCharacterExamples.one_dot_is_not_multiple

theorem character_trailing_not_internal : (
open CWE CWE.PathCharacterExamples in ¬ CWE.PathSpellingSyntax.Internal '.' 1 trailingDot
) :=
CWE.PathCharacterExamples.trailing_dot_is_not_internal

theorem character_public_safe : (
open CWE CWE.PathCharacterExamples in ¬ InternalDotPathInput (vulnerable .internalDot) "public/report.txt"
) :=
CWE.PathCharacterExamples.public_filename_is_safe

theorem character_no_completed_use : (
open CWE CWE.PathCharacterExamples in ∀ mode gate raw, ¬ IncorrectlyResolvedReference (model mode gate).reference raw
) :=
CWE.PathCharacterExamples.no_completed_use_required

theorem character_guarded_output : (
open CWE CWE.PathCharacterExamples in ∀ mode raw returned, select mode raw = some returned → intended returned
) :=
by intro mode raw returned delivered; exact CWE.PathCharacterExamples.select_returns_intended delivered

theorem character_guard_rejects_dot : (
open CWE.PathCharacterExamples in select .internalDot "protected/se.cret" = none
) :=
CWE.PathCharacterExamples.guard_rejects_internal_dot

theorem character_guard_rejects_space : (
open CWE.PathCharacterExamples in select .trailingSpace "protected/secret " = none
) :=
CWE.PathCharacterExamples.guard_rejects_trailing_space

theorem character_guard_preserves_literal : (
open CWE.PathCharacterExamples in select .literal "protected/se.cret" = some ["se.cret", "protected", "sandbox"]
) :=
CWE.PathCharacterExamples.guard_preserves_literal_dot

theorem case_42_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Trailing '.' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → TrailingDotPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_42_no_read_without_41 : (
open CWE CWE.PathCharacterExamples in TrailingDotPathInput (vulnerable .trailingDot) "protected/secret." ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable .trailingDot).reference → ¬ PathEquivalenceDisclosure p "protected/secret.")
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨CWE.PathCharacterExamples.trailing_dot_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_44_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Internal '.' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → InternalDotPathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_44_no_read_without_41 : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (vulnerable .internalDot) "protected/se.cret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable .internalDot).reference → ¬ PathEquivalenceDisclosure p "protected/se.cret")
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨CWE.PathCharacterExamples.internal_dot_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_46_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Trailing ' ' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → TrailingSpacePathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_46_no_read_without_41 : (
open CWE CWE.PathCharacterExamples in TrailingSpacePathInput (vulnerable .trailingSpace) "protected/secret " ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable .trailingSpace).reference → ¬ PathEquivalenceDisclosure p "protected/secret ")
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨CWE.PathCharacterExamples.trailing_space_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_47_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Leading ' ' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → LeadingSpacePathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_47_no_read_without_41 : (
open CWE CWE.PathCharacterExamples in LeadingSpacePathInput (vulnerable .leadingSpace) " protected/secret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable .leadingSpace).reference → ¬ PathEquivalenceDisclosure p " protected/secret")
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨CWE.PathCharacterExamples.leading_space_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_48_to_41 : (
open CWE in ∀ {R T : Type} {m : PathSpellingInput R T} {p : PathEquivalence R T} {q : R}, p.reference = m.reference → (∀ f n t, (PathSpellingSyntax.Internal ' ' 1) f → m.applied q f n t → m.admitted q n → ¬ m.reference.intended q t → (∃ original, p.aliases q original n t) ∧ p.discloses q n t) → InternalSpacePathInput m q → PathEquivalenceDisclosure p q
) :=
CWE.PathSpellingInput.disclosure_of_alias_read

theorem case_48_no_read_without_41 : (
open CWE CWE.PathCharacterExamples in InternalSpacePathInput (vulnerable .internalSpace) "protected/se cret" ∧ (∀ p : PathEquivalence _ _, p.reference = (vulnerable .internalSpace).reference → ¬ PathEquivalenceDisclosure p "protected/se cret")
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨CWE.PathCharacterExamples.internal_space_bypass, ?_⟩
  intro p same
  apply PathEquivalence.no_disclosure_without_use
  rw [same]
  exact fun _ _ used => used

theorem case_43_to_42_refinement : (
open CWE in ∀ {Request Resource : Type} {m : PathSpellingInput Request Resource} {request : Request}
    (h : MultipleTrailingDotPathInput m request),
  TrailingDotPathInput m request
) :=
@CWE.multipleTrailingDot_implies_trailingDot

theorem case_45_to_44_refinement : (
open CWE in ∀ {Request Resource : Type} {m : PathSpellingInput Request Resource} {request : Request}
    (h : MultipleInternalDotPathInput m request),
  InternalDotPathInput m request
) :=
@CWE.multipleInternalDot_implies_internalDot

theorem case_43_one_trailing_dot : (
open CWE CWE.PathCharacterExamples in TrailingDotPathInput (vulnerable .trailingDot) "protected/secret." ∧ ¬ PathSpellingSyntax.Trailing '.' 2 trailingDot
) :=
open CWE CWE.PathCharacterExamples in by
  refine ⟨trailing_dot_bypass, ?_⟩
  rintro ⟨_, _, count, lower, same⟩
  have size := congrArg List.length same
  change 1 = (List.replicate count '.').length at size
  rw [List.length_replicate] at size
  omega

theorem case_45_one_internal_dot : (
open CWE CWE.PathCharacterExamples in InternalDotPathInput (vulnerable .internalDot) "protected/se.cret" ∧ ¬ PathSpellingSyntax.Internal '.' 2 internalDot
) :=
open CWE.PathCharacterExamples in ⟨internal_dot_bypass, one_dot_is_not_multiple⟩

end VulnologyTests.Proofs.PathCharacters
