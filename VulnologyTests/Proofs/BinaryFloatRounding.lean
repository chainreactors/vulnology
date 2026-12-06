import Vulnology.Theories.BinaryFloatRounding

namespace VulnologyTests.Proofs.BinaryFloatRounding

theorem binary_float_nearest_even : (
open BinaryFloat in ∀ (f : Format) (input w : Nat), nearest f input w = true ↔ w ≤ f.lastFinite ∧ ∀ j, j ≤ f.lastFinite → j ≠ w → prefer input (unitsAt f w) (unitsAt f j) (w % 2 == 0) = true
) :=
BinaryFloat.nearest_iff

theorem binary_float_narrowing_spec : (
open BinaryFloat in ∀ {i r : Nat} {values : Int × Int}, narrowing i r = .ok values → ∃ x y, decode .binary64 i = .ok x ∧ decode .binary32 r = .ok y ∧ x.negative = y.negative ∧ values = (x.units, y.units) ∧ ∀ j, j ≤ Format.binary32.lastFinite → j ≠ r % Format.binary32.signBit → prefer x.magnitude y.magnitude (unitsAt .binary32 j) (r % Format.binary32.signBit % 2 == 0) = true
) :=
@BinaryFloat.narrowing_spec

end VulnologyTests.Proofs.BinaryFloatRounding
