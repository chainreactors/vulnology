import Vulnology.Theories.NaturalThreshold

namespace VulnologyTests.Proofs.NaturalThreshold

theorem natural_threshold_agreement : (
∀ {minimum value : Nat} (b : NaturalThreshold.Bound minimum), b.permits value → (b.shortfall = true ↔ value < minimum)
) :=
@NaturalThreshold.Bound.agrees

theorem natural_threshold_respects_input_bounds : (
∀ {minimum value : Nat} {lower upper : Option Nat} {b : NaturalThreshold.Bound minimum}, (∀ n, lower = some n → n ≤ value) → (∀ n, upper = some n → value ≤ n) → NaturalThreshold.classify minimum lower upper = .ok b → b.permits value
) :=
@NaturalThreshold.classify_permits

theorem natural_threshold_explicit_zero : (
NaturalThreshold.classify 0 none none = .ok (.enough 0 (Nat.le_refl _))
) :=
rfl

theorem natural_threshold_contradictory_zero : (
NaturalThreshold.classify 0 (some 3) (some 2) = .error .reversed
) :=
rfl

theorem natural_threshold_upper_alone : (
NaturalThreshold.classify 4 none (some 3) = .ok (.below 3 (by decide))
) :=
rfl

theorem natural_threshold_lower_at_threshold : (
NaturalThreshold.classify 4 (some 4) none = .ok (.enough 4 (Nat.le_refl _))
) :=
rfl

theorem natural_threshold_missing_lower : (
NaturalThreshold.classify 4 none (some 4) = .error .missingLower
) :=
rfl

theorem natural_threshold_missing_upper : (
NaturalThreshold.classify 4 (some 3) none = .error .missingUpper
) :=
rfl

theorem natural_threshold_straddles_threshold : (
NaturalThreshold.classify 4 (some 3) (some 4) = .error .overlap
) :=
rfl

end VulnologyTests.Proofs.NaturalThreshold
