import Vulnology.Theories.BinaryFloat

namespace VulnologyTests.Proofs.BinaryFloat

theorem binary_float_smallest_input : (
open _root_.BinaryFloat in (decode .binary64 1).map Finite.units = .ok 1
) :=
by rfl

theorem binary_float_smallest_result : (
open _root_.BinaryFloat in (decode .binary32 1).map Finite.units = .ok (Int.ofNat (1 <<< 925))
) :=
by rfl

theorem binary_float_negative_zero : (
open _root_.BinaryFloat in narrowing (2 ^ 63) (2 ^ 31) = .ok (0, 0)
) :=
by rfl

theorem binary_float_outside_word : (
open _root_.BinaryFloat in narrowing (2 ^ 64) 0 = .error .outsideWord
) :=
by rfl

theorem binary_float_nonfinite : (
open _root_.BinaryFloat in narrowing 0 0x7fc00000 = .error .nonfinite
) :=
by rfl

theorem binary_float_out_of_range : (
open _root_.BinaryFloat in narrowing 0x7fefffffffffffff 0x7f7fffff = .error .outsideTargetRange
) :=
by rfl

theorem binary_float_upper_even : (
open _root_.BinaryFloat in (narrowing 0x3ff0000030000000 0x3f800002).isOk = true
) :=
by rfl

theorem binary_float_largest_finite : (
open _root_.BinaryFloat in (narrowing 0x47efffffe0000000 0x7f7fffff).isOk = true
) :=
by rfl

end VulnologyTests.Proofs.BinaryFloat
