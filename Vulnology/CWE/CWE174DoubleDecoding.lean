import Vulnology.CWE.DataTransformation
import Vulnology.CWE.DecodingOccurrences

/-! CWE-174 (Base in the pinned catalogue): two distinct actual decodings of
the same original data and representation layer. Re-decoding a derived value
or independently decoding the original twice can both qualify. No changed
bytes, unsafe output, current exploit, or causal ordering is required. -/
namespace CWE

def DoubleDecodingOfSameData
    (m : DecodingOccurrences Occurrence Data Layer Scheme Value) (origin : Data) : Prop :=
  ∃ first second,
    first ≠ second ∧ m.decoding.inScope first ∧ m.decoding.inScope second ∧
    m.decoding.Applied first ∧ m.decoding.Applied second ∧
    m.origin first = origin ∧ m.origin second = origin ∧
    m.layer first = m.layer second ∧ m.scheme first = m.scheme second

theorem uniqueLayerDecoding_excludes_174
    {m : DecodingOccurrences Occurrence Data Layer Scheme Value} {origin}
    (unique : ∀ first second,
      m.decoding.inScope first → m.decoding.inScope second →
      m.decoding.Applied first → m.decoding.Applied second →
      m.origin first = origin → m.origin second = origin →
      m.layer first = m.layer second → m.scheme first = m.scheme second → first = second) :
    ¬ DoubleDecodingOfSameData m origin := by
  rintro ⟨first, second, different, a, b, c, d, e, f, g, h⟩
  exact different (unique first second a b c d e f g h)

end CWE
