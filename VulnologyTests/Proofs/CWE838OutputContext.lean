import Vulnology.CWE.CWE838OutputContext

namespace VulnologyTests.Proofs.CWE838OutputContext

theorem case_838_mismatch_with_structure_loss : (
open CWE in ∀ {I W M S C E : Type} {m : OutputEncodingContext I W M S C E} {i}, InappropriateEncodingForOutputContext m i → (∀ w c e, m.output.flow.produced i w → m.selectedFor i w c e → m.accepts c e = some false → ∃ outcome, m.output.flow.interpret w outcome ∧ m.output.structureOf outcome ≠ some (m.output.intendedStructure i)) → ImproperOutputEncoding m.output i
) :=
CWE.outputContextMismatch_with_shape_loss

end VulnologyTests.Proofs.CWE838OutputContext
