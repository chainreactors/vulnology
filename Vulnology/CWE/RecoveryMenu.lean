import Vulnology.CWE.FailureObservation
import Vulnology.CWE.CWE636InsecureRecovery

namespace CWE

/-- The finite review enumerates separately the responses possible in the
environment and those permitted by the design for this error. -/
structure RecoveryMenu (State : Type) where
  failed : Bool
  available : List State
  permitted : List State
  atLeastAsSecure : State → State → Bool

namespace RecoveryMenu
variable [DecidableEq R]

def model (d : RecoveryMenu R) : RecoveryDesign Unit Unit R where
  toExceptionalConditions := ExceptionalConditions.observed d.failed true
  specified _ _ := True
  available _ _ r := r ∈ d.available
  permits _ _ r := r ∈ d.permitted
  atLeastAsSecure _ _ a b := d.atLeastAsSecure a b = true

def choices (d : RecoveryMenu R) := d.available.filter d.permitted.contains

def hasBetter (d : RecoveryMenu R) (r : R) :=
  d.available.any fun x => !d.permitted.contains x && d.atLeastAsSecure x r && !d.atLeastAsSecure r x

def violated (d : RecoveryMenu R) := d.failed && !d.choices.isEmpty && d.choices.all d.hasBetter

theorem choices_iff (d : RecoveryMenu R) (r : R) :
    r ∈ d.choices ↔ d.model.selectable () () r := by simp [choices, model, RecoveryDesign.selectable]

theorem hasBetter_iff (d : RecoveryMenu R) (r : R) :
    d.hasBetter r = true ↔ d.model.excludedAlternative () () r := by
  simp [hasBetter, RecoveryDesign.excludedAlternative, RecoveryDesign.better, model, and_assoc]

theorem correct (d : RecoveryMenu R) : d.violated = true ↔ NotFailingSecurely d.model () := by
  simp only [violated, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, hasBetter_iff, choices_iff]
  change ((_ ∧ _) ∧ _) ↔ ∃ _ : Unit, True ∧ True ∧ _ ∧ True ∧ _ ∧ _
  simp only [exists_const, true_and]
  constructor
  · rintro ⟨⟨failed, nonempty⟩, all⟩
    have ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨(), failed, ⟨r, (choices_iff _ _).mp hr⟩, all⟩
  · rintro ⟨⟨⟩, failed, ⟨r, hr⟩, all⟩
    exact ⟨⟨failed, List.ne_nil_of_mem ((choices_iff _ _).mpr hr)⟩, all⟩

end RecoveryMenu
end CWE
