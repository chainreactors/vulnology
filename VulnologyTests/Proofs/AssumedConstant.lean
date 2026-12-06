import Vulnology.CWE.AssumedConstant

namespace VulnologyTests.Proofs.AssumedConstant

theorem assumed_constant_reference : (
open CWE in ∀ {I V : Type} {m : AssumedConstant I V} {observed : I → V → Prop}, (∀ i v, m.feasible i → observed i v → v = m.original) → ¬ m.changed observed
) :=
fun h => CWE.AssumedConstant.preserves h

end VulnologyTests.Proofs.AssumedConstant
