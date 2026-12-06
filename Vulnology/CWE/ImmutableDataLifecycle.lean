import Vulnology.CWE.AssumedImmutableData
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.AssumedConstant

/-- Read the same element in a reachable lifecycle state and relate the
protocol's independent control obligation to preservation of its reference. -/
theorem to_lifecycle {m : AssumedConstant I V} {adversarial : Prop} {effective : I → Option V}
    {p : ResourceProtocol S E R} {initial : S} {resource : R} (read : S → Option V)
    (bad : ModificationOfAssumedImmutableData m adversarial effective)
    (reaches : ∀ i v, m.feasible i → effective i = some v → ∃ events final,
      TransitionSystem.Runs p.step initial events final ∧ p.inScope final resource ∧ read final = some v)
    (invariant : ∀ s, p.controlled s resource → read s = some m.original) : ImproperResourceControl p initial := by
  obtain ⟨_,_,i,v,feasible,changed,ne⟩ := bad
  obtain ⟨events,s,steps,scope,actual⟩ := reaches i v feasible changed
  exact ⟨events,s,steps,fun safe => ne (Option.some.inj (actual.symm.trans (invariant s (safe resource scope))))⟩

end CWE.AssumedConstant
