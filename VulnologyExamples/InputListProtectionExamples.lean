import VulnologyExamples.ValidationExamples
import Vulnology.CWE.CWE184IncompleteDenylist

namespace CWE.ListProtectionExamples

def safe (input : Nat) : Prop := input % 10 ≠ 0

instance (input : Nat) : Decidable (safe input) := inferInstanceAs (Decidable (_ ≠ _))

abbrev policy (mode : InputListMode) (entries : List Nat) (check : Nat → Option Bool) :
    InputListProtection Nat Nat where
  validation := { site := ValidationExamples.site check, property := safe }
  project := id
  entries := entries
  mode := mode
  reliesOnList := fun _ => True

def allowCheck (entries : List Nat) (input : Nat) : Option Bool :=
  some (decide (input ∈ entries))

def denyCheck (entries : List Nat) (input : Nat) : Option Bool :=
  some (decide (input ∉ entries))

abbrev permissive := policy .allow [1, 10] (allowCheck [1, 10])
abbrev incomplete := policy .deny [0] (denyCheck [0])

theorem unsafe_explicitly_allowed : PermissiveAllowlist permissive 10 := by
  exact ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, rfl, by decide, by decide⟩

theorem unsafe_input_omitted : IncompleteDenylist incomplete 10 := by
  exact ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, rfl, by decide, by decide⟩

theorem permissive_actual_acceptance : ImproperInputValidation permissive.validation 10 :=
  permissiveAllowlist_with_acceptance_implies_improperInputValidation unsafe_explicitly_allowed rfl

theorem incomplete_actual_acceptance : ImproperInputValidation incomplete.validation 10 :=
  incompleteDenylist_with_acceptance_implies_improperInputValidation unsafe_input_omitted rfl

theorem safe_allowed_input_is_not_a_defect : ¬ PermissiveAllowlist permissive 1 :=
  fun h => h.2.2.2 (by decide)

theorem safe_unlisted_input_is_not_a_defect : ¬ IncompleteDenylist incomplete 1 :=
  fun h => h.2.2.2 (by decide)

theorem dangerous_denied_entry_is_not_allowlisted : ¬ PermissiveAllowlist incomplete 0 :=
  fun h => InputListMode.noConfusion h.2.1

theorem unlisted_allow_input_is_not_denylist_omission : ¬ IncompleteDenylist permissive 20 :=
  fun h => InputListMode.noConfusion h.2.1

abbrev notRelied := { permissive with reliesOnList := fun _ => False }

theorem unrelated_list_is_not_protection : ¬ PermissiveAllowlist notRelied 10 := fun h => h.1.2

theorem sound_allowlist_excludes_defect (entries : List Nat)
    (sound : ∀ entry, entry ∈ entries → safe entry) (input : Nat) :
    ¬ PermissiveAllowlist (policy .allow entries (allowCheck entries)) input :=
  safeAllowlistedInputs_exclude_permissiveAllowlist (fun current _ listed => sound current listed) input

abbrev resolvedDeny : InputListProtection Nat Nat :=
  { policy .deny [0] (fun input => denyCheck [0] (input % 10)) with project := fun input => input % 10 }

theorem complete_projected_denylist_excludes_defect (input : Nat) :
    ¬ IncompleteDenylist resolvedDeny input := by
  apply allUnsafeInputsListed_excludes_incompleteDenylist
  intro current _ notSafe
  have zero : current % 10 = 0 := by
    change ¬ (current % 10 ≠ 0) at notSafe
    omega
  change current % 10 ∈ [0]
  simp [zero]

abbrev guardedAllow := policy .allow [1, 10] ValidationExamples.resolvedCheck
abbrev guardedDeny := policy .deny [0] ValidationExamples.resolvedCheck

theorem independent_guard_compensates_for_allowlist :
    PermissiveAllowlist guardedAllow 10 ∧ ¬ ImproperInputValidation guardedAllow.validation 10 := by
  refine ⟨⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, rfl, by decide, by decide⟩, ?_⟩
  exact correctValidation_excludes_improperInputValidation (Decision.correct_decide (10 % 10 ≠ 0))

theorem independent_guard_compensates_for_denylist :
    IncompleteDenylist guardedDeny 10 ∧ ¬ ImproperInputValidation guardedDeny.validation 10 := by
  refine ⟨⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, rfl, by decide, by decide⟩, ?_⟩
  exact correctValidation_excludes_improperInputValidation (Decision.correct_decide (10 % 10 ≠ 0))

theorem allowCheck_sound_with_policy {entries : List Nat} {input : Nat}
    (sound : ∀ entry, entry ∈ entries → entry ≠ 0)
    (accepted : allowCheck entries input = some true) : input ≠ 0 := by
  apply sound input
  have equal := Option.some.inj accepted
  exact of_decide_eq_true equal

end CWE.ListProtectionExamples
