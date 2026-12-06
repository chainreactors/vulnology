import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.PerformedValidation
import Vulnology.CWE.BufferBounds

namespace CWE.IndexValidation

/-- Observe the validator for a received (target, position) pair. The extent
is the independently specified extent of that same target. -/
def bounded (extent : Resource → Nat) (check : Nat → Int → Bool) : IndexValidation (Resource × Int) Resource where
  site := ValidationSite.performed (fun i => check (extent i.1) i.2)
  target := Prod.fst
  position := Prod.snd
  admissible r := BufferPositionValid (extent r)

theorem bounded_iff (extent : Resource → Nat) (check : Nat → Int → Bool) (r : Resource) (i : Int) :
    ImproperIndexValidation (bounded extent check) (r, i) ↔
      ¬ (check (extent r) i = true ↔ BufferPositionValid (extent r) i) :=
  InputValidation.performed_iff (v := (bounded extent check).validation) rfl (r, i)

theorem strict_bounds {check : Nat → Int → Bool}
    (returns : ∀ n i, check n i = decide (0 ≤ i ∧ i < (n : Int)))
    (extent : Resource → Nat) (r : Resource) (i : Int) :
    ¬ ImproperIndexValidation (bounded extent check) (r, i) := by
  rw [bounded_iff, returns]
  exact fun wrong => wrong decide_eq_true_iff

theorem inclusive_bounds {check : Nat → Int → Bool}
    (returns : ∀ n i, check n i = decide (0 ≤ i ∧ i ≤ (n : Int)))
    (extent : Resource → Nat) (r : Resource) (i : Int) :
    ImproperIndexValidation (bounded extent check) (r, i) ↔ i = (extent r : Int) := by
  rw [bounded_iff, returns]
  simp only [decide_eq_true_eq, BufferPositionValid]
  omega

end CWE.IndexValidation
