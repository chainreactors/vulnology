import Vulnology.CWE.SessionIdentifierLength

namespace VulnologyTests.Proofs.SessionIdentifierLength

theorem case_6_to_334 : (
open CWE in ∀ {App Gen U Value : Type} {c : SessionLengthConfig App Gen U} {a : App} {r : SpaceRule Gen Value}, J2EEInsufficientSessionIDLength c a → ∀ capacity : U → Nat → Nat, (∀ g u n, c.schemes.applied a g → c.measured a g u = some n → ∃ space ∈ r.enumerate g, space.values.length ≤ capacity u n) → (∀ u m n, c.required a = some (u,m) → n < m → capacity u n < r.minimum) → SmallSpaceOfRandomValues c.schemes a r
) :=
fun bad cap bounded policy => CWE.SessionLengthConfig.to_small_space bad cap bounded policy

theorem case_6_equal_length : (
open CWE.SessionLength in ¬ (Observation.mk 16 .bytes 16).finding
) :=
by decide

theorem case_6_short_hex_width : (
open CWE.SessionLength in (Observation.mk 8 .hexDigits 17).finding
) :=
by decide

end VulnologyTests.Proofs.SessionIdentifierLength
