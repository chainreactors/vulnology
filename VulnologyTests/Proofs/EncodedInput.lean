import Vulnology.CWE.EncodedInput

namespace VulnologyTests.Proofs.EncodedInput

theorem case_173_handling : (
open CWE CWE.EncodedInput in ∀ e : Observation, ImproperHandlingOfAlternateEncoding e.model () ↔ e.model.qualifies () .alternate ∧ ¬ e.permits e.actual
) :=
fun e => e.meaning_iff .alternate

theorem case_175_handling : (
open CWE CWE.EncodedInput in ∀ e : Observation, ImproperHandlingOfMixedEncoding e.model () ↔ e.model.qualifies () .mixed ∧ ¬ e.permits e.actual
) :=
fun e => e.meaning_iff .mixed

theorem case_176_handling : (
open CWE CWE.EncodedInput in ∀ e : Observation, ImproperHandlingOfUnicodeEncoding e.model () ↔ e.model.qualifies () .unicode ∧ ¬ e.permits e.actual
) :=
fun e => e.meaning_iff .unicode

end VulnologyTests.Proofs.EncodedInput
