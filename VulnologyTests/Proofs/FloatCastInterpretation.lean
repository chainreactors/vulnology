import Vulnology.CWE.FloatCastInterpretation

namespace VulnologyTests.Proofs.FloatCastInterpretation

theorem binary_cast_fractional : (
open CWE CWE.FloatCast in ∀ (e : Evidence) (use), InsufficientRealNumberPrecision (e.precision use) () ↔ fraction e.result ≠ fraction e.input ∧ ¬ e.within e.input e.result
) :=
CWE.FloatCast.precision_iff

theorem binary_cast_conversion : (
open CWE CWE.FloatCast in ∀ (e : Evidence) (use), IncorrectNumericConversion (e.conversion use) () ↔ ¬ e.within e.input e.result
) :=
CWE.FloatCast.conversion_iff

theorem binary_cast_truncation : (
open CWE CWE.FloatCast in ∀ (e : Evidence) (use), NumericTruncation (e.conversion use) () ↔ ¬ e.within e.input e.result
) :=
CWE.FloatCast.truncation_iff

end VulnologyTests.Proofs.FloatCastInterpretation
