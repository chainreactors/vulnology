import Vulnology.CWE.AssumedImmutableData

namespace VulnologyTests.Proofs.AssumedImmutableData

theorem case_471_preserved_value : (
open CWE in ∀ {I V : Type} {m : AssumedConstant I V} {a : Prop} {effect : I → Option V}, (∀ i v, m.feasible i → effect i = some v → v = m.original) → ¬ ModificationOfAssumedImmutableData m a effect
) :=
fun sound bad => CWE.AssumedConstant.preserves (fun i v h r => sound i v h r) bad.2

end VulnologyTests.Proofs.AssumedImmutableData
