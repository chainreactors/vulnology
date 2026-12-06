import Vulnology.CWE.ImmutableDataLifecycle

namespace VulnologyTests.Proofs.ImmutableDataLifecycle

theorem case_471_to_664 : (
open CWE in ∀ {I V S E R : Type} {m : AssumedConstant I V} {a : Prop} {effective : I → Option V} {p : ResourceProtocol S E R} {initial : S} {resource : R} (read : S → Option V), ModificationOfAssumedImmutableData m a effective → (∀ i v, m.feasible i → effective i = some v → ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.inScope final resource ∧ read final = some v) → (∀ s, p.controlled s resource → read s = some m.original) → ImproperResourceControl p initial
) :=
fun read bad reachable invariant => CWE.AssumedConstant.to_lifecycle read bad reachable invariant

end VulnologyTests.Proofs.ImmutableDataLifecycle
