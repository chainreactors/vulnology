import Vulnology.CWE.CryptographicMethodSource

namespace CWE.CryptographicMethod.Source

/-- An adverse width decision proves a cardinality shortfall for the observed
configured method and an explicitly security-relevant requirement. -/
theorem Criterion.risky_output_space (c : Criterion) (method : DigestMethod)
    (assessed : c.classify method = .ok .risky) :
    c.securityRequirement = some true ∧ 16 ^ method.hexChars < 2 ^ c.minimumOutputBits := by
  have decisive : c.securityRequirement = some true ∧ 4 * method.hexChars < c.minimumOutputBits := by
    cases req : c.securityRequirement with
    | none =>
      simp [classify, req, CheckedInput.require, bind, Except.bind, pure, Except.pure] at assessed
      repeat' split at assessed <;> try contradiction
    | some r =>
      cases r <;> simp [classify, req, CheckedInput.require, bind, Except.bind, pure, Except.pure] at assessed
      all_goals repeat' (split at assessed <;> try contradiction)
      all_goals cases assessed
      exact ⟨rfl, by assumption⟩
  refine ⟨decisive.1, ?_⟩
  calc
    16 ^ method.hexChars = (2 ^ 4) ^ method.hexChars := rfl
    _ = 2 ^ (4 * method.hexChars) := (Nat.pow_mul ..).symm
    _ < 2 ^ c.minimumOutputBits := Nat.pow_lt_pow_of_lt (by decide) decisive.2

end CWE.CryptographicMethod.Source
