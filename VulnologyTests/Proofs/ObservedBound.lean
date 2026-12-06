import Vulnology.CWE.ObservedBound

namespace VulnologyTests.Proofs.ObservedBound

theorem bound_store_difference : (
open CWE CWE.BoundCalculation in ∀ (expected actual : Int) use, OffByOne (observed expected actual use) () ↔ actual = expected + 1 ∨ actual = expected - 1
) :=
open CWE CWE.BoundCalculation in observed_iff

theorem bound_store_consumed_parent : (
open CWE CWE.BoundCalculation in ∀ (expected actual : Int) (use : SensitiveUse), OffByOne (observed expected actual (some use)) () → IncorrectCalculation (observed expected actual (some use)).calculation ()
) :=
open CWE CWE.BoundCalculation in incorrect_of_observed_offByOne

theorem bound_store_unused_parent : (
open CWE CWE.BoundCalculation in ∀ (expected actual : Int), ¬ IncorrectCalculation (observed expected actual none).calculation ()
) :=
open CWE CWE.BoundCalculation in unused_excludes_parent

theorem bound_store_negative_mathematical_limit : (
open CWE CWE.BoundCalculation in OffByOne (observed (-1) 0 none) ()
) :=
open CWE CWE.BoundCalculation in (observed_iff ..).mpr (by decide)

end VulnologyTests.Proofs.ObservedBound
