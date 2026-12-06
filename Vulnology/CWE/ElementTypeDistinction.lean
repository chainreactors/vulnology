import Vulnology.CWE.DistinctionObservation

namespace CWE

/-- A missing or mistaken distinction between element types leads to a
particular insecure behavior that correct type handling avoids. -/
def InsufficientTypeDistinction {Kind Effect : Type} (o : DistinctionObservation Kind Effect)
    (kinds : List Kind) (insecure : Effect → Prop) : Prop :=
  o.actual ∈ kinds ∧ (∃ other ∈ kinds, other ≠ o.actual) ∧ o.assumed ≠ some o.actual ∧ insecure o.effect ∧ ¬ insecure o.correctedEffect

instance {Kind Effect : Type} [DecidableEq Kind] (o : DistinctionObservation Kind Effect)
    (kinds : List Kind) (insecure : Effect → Prop) [DecidablePred insecure] : Decidable (InsufficientTypeDistinction o kinds insecure) := by
  unfold InsufficientTypeDistinction
  infer_instance

theorem typeDistinction_unrelated {Kind Effect : Type} (o : DistinctionObservation Kind Effect)
    (kinds : List Kind) (insecure : Effect → Prop) (persists : insecure o.correctedEffect) :
    ¬ InsufficientTypeDistinction o kinds insecure := fun h => h.2.2.2.2 persists

end CWE
