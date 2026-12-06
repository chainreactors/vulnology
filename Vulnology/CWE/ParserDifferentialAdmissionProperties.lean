import Vulnology.CWE.ParserDifferentialInput

namespace CWE.ParserDifferentialInput

/-- Parser identity, format and security projection are independent of the
ordered input. A successful admission for one input justifies admission of a
different known input with exactly the same metadata, not an empty-input fallback. -/
theorem admission_preserves_metadata_for_other_inputs (environment input request known other)
    (initial : admit environment (some input) request = .ok known) :
    admit environment (some other) request = .ok { known with input := other } := by
  simp only [admit, bind, Except.bind, pure, Except.pure] at initial
  repeat' first | split at initial | contradiction
  all_goals simp_all [admit, CheckedInput.require, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]
  all_goals cases initial <;> simp

end CWE.ParserDifferentialInput
