import Vulnology.CWE.LowerLevelLayout

namespace CWE

/-- Both interpretations apply to the same received bytes. The value type
can also describe structured values. Orders need not be limited to endian pairs. -/
structure ByteOrderUse (Order Bytes Value : Type) where
  receivedFromUpstream : Prop
  wire : Bytes
  upstreamOrder : Order
  readsAs : Order
  decode : Order → Bytes → Value
  consumes : Value → Prop

def ByteOrderUse.layout (u : ByteOrderUse O B V) : LayoutUse O :=
  ⟨.protocol, u.upstreamOrder, (· = u.readsAs), u.consumes (u.decode u.readsAs u.wire)⟩

def UseOfIncorrectByteOrdering (u : ByteOrderUse O B V) : Prop :=
  u.receivedFromUpstream ∧ u.consumes (u.decode u.readsAs u.wire) ∧
    u.decode u.readsAs u.wire ≠ u.decode u.upstreamOrder u.wire

theorem ByteOrderUse.invalid_layout {u : ByteOrderUse O B V} (bad : UseOfIncorrectByteOrdering u) :
    RelianceOnDataMemoryLayout u.layout := by
  refine ⟨bad.2.1, fun same => bad.2.2 ?_⟩
  exact congrArg (fun order => u.decode order u.wire) same.symm

theorem ByteOrderUse.same_value {u : ByteOrderUse O B V}
    (same : u.decode u.readsAs u.wire = u.decode u.upstreamOrder u.wire) :
    ¬ UseOfIncorrectByteOrdering u := fun bad => bad.2.2 same

theorem ByteOrderUse.unchanged_reading {u : ByteOrderUse O B V}
    (read : u.consumes (u.decode u.readsAs u.wire)) (wrong : u.upstreamOrder ≠ u.readsAs)
    (same : u.decode u.readsAs u.wire = u.decode u.upstreamOrder u.wire) :
    RelianceOnDataMemoryLayout u.layout ∧ ¬ UseOfIncorrectByteOrdering u :=
  ⟨⟨read,wrong⟩,u.same_value same⟩

end CWE
