import Vulnology.CWE.SourceSizedAccess
import Vulnology.Theories.ObservedCall

namespace CWE.SourceSizedAccess

/-- One observed forward read admitted exactly this prefix. The approved length
is independent of the source size, target extent and count actually observed. -/
def prefixRead (source target count approved : Nat) (distinct : Bool) (within : count ≤ source) : Observation :=
  ⟨⟨target, 0, source, count, approved, false, within⟩, source, distinct, .source, count, within⟩

theorem checked_prefix (source target count approved : Nat) (distinct : Bool)
    (within : count ≤ source) (fit : count ≤ target) :
    let o := prefixRead source target count approved distinct within
    ¬ o.finding ∧ ¬ IncorrectBufferAccessLength o.target.model () := by
  dsimp only
  let o := prefixRead source target count approved distinct within
  constructor
  · intro bad
    have invalid := (o.decision.mp bad).2.2.2.2
    simp [Observation.possible, SequentialBufferAccess.Observation.violated, o, prefixRead] at invalid
    omega
  · intro wrong
    have invalid := o.target.violated_iff.mpr wrong
    simp [o, prefixRead, SequentialBufferAccess.Observation.violated] at invalid
    omega

end CWE.SourceSizedAccess
