/-! Ordered integer ranges and exact wrapping laws, shared independently of
calculation occurrences, validation sites and executable fixture protocols. -/
namespace CWE

structure IntegerRange where
  lower : Int
  upper : Int
  ordered : lower ≤ upper

/-- Mathematical unsigned 64-bit range; a source adapter must establish that
its selected machine type has this representation. -/
def IntegerRange.unsigned64 : IntegerRange := ⟨0, 18446744073709551615, by decide⟩

def IntegerRange.Contains (range : IntegerRange) (value : Int) : Prop :=
  range.lower ≤ value ∧ value ≤ range.upper

def IntegerRange.wrap (range : IntegerRange) (value : Int) : Int :=
  range.lower + (value - range.lower) % (range.upper - range.lower + 1)

theorem IntegerRange.wrap_in_range (range : IntegerRange) (value : Int) :
    range.Contains (range.wrap value) := by
  have positive : 0 < range.upper - range.lower + 1 := by have := range.ordered; omega
  have nonnegative := Int.emod_nonneg (value - range.lower) (by omega :
    range.upper - range.lower + 1 ≠ 0)
  have bounded := Int.emod_lt_of_pos (value - range.lower) positive
  unfold Contains wrap
  omega

theorem IntegerRange.wrap_eq_self (range : IntegerRange) (value : Int)
    (valid : range.Contains value) : range.wrap value = value := by
  have remainder : (value - range.lower) % (range.upper - range.lower + 1) =
      value - range.lower := Int.emod_eq_of_lt (by have := valid.1; omega) (by
        have := valid.2; omega)
  unfold wrap
  rw [remainder]
  omega

end CWE
