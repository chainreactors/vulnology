import Vulnology.CWE.ByteOrderUse

namespace VulnologyTests.Proofs.ByteOrderUse

theorem case_198_invalid_layout : (
open CWE in ∀ {O B V : Type} {u : ByteOrderUse O B V}, UseOfIncorrectByteOrdering u → RelianceOnDataMemoryLayout u.layout
) :=
@CWE.ByteOrderUse.invalid_layout

theorem case_198_equivalent_values : (
open CWE in ∀ {O B V : Type} {u : ByteOrderUse O B V}, u.decode u.readsAs u.wire = u.decode u.upstreamOrder u.wire → ¬ UseOfIncorrectByteOrdering u
) :=
@CWE.ByteOrderUse.same_value

theorem case_198_layout_with_unchanged_reading : (
open CWE in ∀ {O B V : Type} {u : ByteOrderUse O B V}, u.consumes (u.decode u.readsAs u.wire) → u.upstreamOrder ≠ u.readsAs → u.decode u.readsAs u.wire = u.decode u.upstreamOrder u.wire → RelianceOnDataMemoryLayout u.layout ∧ ¬ UseOfIncorrectByteOrdering u
) :=
@CWE.ByteOrderUse.unchanged_reading

end VulnologyTests.Proofs.ByteOrderUse
