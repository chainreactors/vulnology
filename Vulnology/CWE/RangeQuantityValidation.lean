import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.PerformedValidation
import Vulnology.CWE.NumericRangeProtocol

namespace CWE.NumericRangeProtocol

/-- The received integer is an amount. Its approved range is fixed for
this use, and its verdict comes from the checker's final admission. -/
def quantity (range : IntegerRange) (check : Checker) : ProjectedValidation Int Int where
  site := ValidationSite.performed (fun n => (check ⟨range, n⟩).accepted)
  extract := id
  valid := range.Contains

theorem quantity_iff (range check n) : ImproperQuantityValidation (quantity range check) n ↔
    ¬ ((check ⟨range, n⟩).accepted = true ↔ range.Contains n) :=
  InputValidation.performed_iff (v := (quantity range check).validation) rfl n

theorem repaired_quantity (range n) : ¬ ImproperQuantityValidation (quantity range repaired) n :=
  fun bad => (quantity_iff ..).mp bad (repaired_accepted_iff ⟨range, n⟩)

theorem maximum_only_quantity (range : IntegerRange) (n : Int) :
    ImproperQuantityValidation (quantity range maximumOnly) n ↔ n < range.lower := by
  rw [quantity_iff]
  simp only [maximumOnly, decide_eq_true_eq, IntegerRange.Contains]
  have ordered := range.ordered
  omega

end CWE.NumericRangeProtocol
