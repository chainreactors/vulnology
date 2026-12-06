import Vulnology.CWE.CWE116OutputEncoding

namespace CWE

/-- The source adapter binds a used or specified encoding and a destination
to the same generated wire. A receiver can accept several equivalent encodings.
An unassessed combination is kept distinct from a known mismatch. -/
structure OutputEncodingContext (Input Wire Meaning Shape Context Scheme : Type) where
  output : OutputEncoding Input Wire Meaning Shape
  selectedFor : Input → Wire → Context → Scheme → Prop
  accepts : Context → Scheme → Option Bool

def InappropriateEncodingForOutputContext {Input Wire Meaning Shape Context Scheme : Type}
    (m : OutputEncodingContext Input Wire Meaning Shape Context Scheme) (input : Input) : Prop :=
  m.output.flow.inScope input ∧ ∃ wire context scheme,
    m.output.flow.produced input wire ∧ m.selectedFor input wire context scheme ∧
      m.accepts context scheme = some false

/-- A scheme mismatch implies CWE-116 when an interpretation of that very
message also loses its required structure. A mismatch alone need not do so. -/
theorem outputContextMismatch_with_shape_loss {I W M S C E : Type}
    {m : OutputEncodingContext I W M S C E} {i}
    (h : InappropriateEncodingForOutputContext m i)
    (loss : ∀ w c e, m.output.flow.produced i w → m.selectedFor i w c e →
      m.accepts c e = some false → ∃ outcome, m.output.flow.interpret w outcome ∧
        m.output.structureOf outcome ≠ some (m.output.intendedStructure i)) :
    ImproperOutputEncoding m.output i := by
  obtain ⟨inScope, w, c, e, produced, selected, mismatch⟩ := h
  obtain ⟨outcome, decoded, changed⟩ := loss w c e produced selected mismatch
  exact ⟨inScope, w, outcome, produced, decoded, changed⟩

end CWE
