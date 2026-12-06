import Vulnology.CWE.TextCodecSource

namespace VulnologyTests.Proofs.TextCodecSource

theorem case_838_mismatch_with_identical_text : (
open CWE CWE.TextCodec in ∀ (r : Report) (shape : String → Nat), r.selected ≠ r.expected → r.decoded = r.input → InappropriateEncodingForOutputContext (r.context shape) r.input ∧ ¬ ImproperOutputEncoding (r.context shape).output r.input
) :=
open CWE.TextCodec in fun r shape different same => ⟨(mismatch_iff r shape).mpr different, same_text_preserves_shape r shape same⟩

end VulnologyTests.Proofs.TextCodecSource
