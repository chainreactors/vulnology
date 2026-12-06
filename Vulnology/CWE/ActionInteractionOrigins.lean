import Vulnology.CWE.CWE837SingleUniqueAction
import Vulnology.CWE.CWE799InteractionFrequency

namespace CWE

def InteractionFrequency.countedEvents (f : InteractionFrequency A C E) (a : A) (c : C) : List E :=
  (f.events c).filter (f.counts a c)

/-- An independently specified origin relation binds an item to the actual
event at its ordinal in the filtered history. The same event position
cannot account for two different items. -/
def DistinctInteractionOrigins (items : α → Prop) (events : List E) (originates : α → Nat → E → Prop) : Prop :=
  ∃ index : Subtype items → Fin events.length,
    (∀ x, originates x.val (index x).val (events.get (index x))) ∧ ∀ x y, index x = index y → x = y

private theorem one_lt_count_of_distinct_origins {items : α → Prop} {events : List E} {originates}
    (origins : DistinctInteractionOrigins items events originates) {x y} (hx : items x) (hy : items y) (ne : x ≠ y) :
    1 < events.length := by
  rcases origins with ⟨origin, _, injective⟩
  let i := origin ⟨x, hx⟩
  let j := origin ⟨y, hy⟩
  have distinct : i.val ≠ j.val := fun eq => ne (congrArg Subtype.val (injective _ _ (Fin.ext eq)))
  have := i.isLt
  have := j.isLt
  omega

theorem singleAction_implies_interactionFrequency {m : ActorAction A C O V}
    {f : InteractionFrequency A C E} {a c} {performedBy : O → Nat → E → Prop} {selectedBy : V → Nat → E → Prop}
    (possible : m.feasible a c → f.feasible a c) (limit : f.maximum a c = some 1)
    (performances : m.operations.onceOnly a c → DistinctInteractionOrigins (m.operations.performs a c) (f.countedEvents a c) performedBy)
    (choices : m.requiresUnique a c → DistinctInteractionOrigins (m.active a c) (f.countedEvents a c) selectedBy)
    (violation : ImproperEnforcementOfSingleUniqueAction m a c) :
    ImproperControlOfInteractionFrequency f a c := by
  refine ⟨possible violation.1, 1, limit, ?_⟩
  rw [InteractionFrequency.count, List.countP_eq_length_filter]
  rcases violation.2 with ⟨i, once, hi, j, ne, hj⟩ | ⟨unique, x, y, ne, hx, hy⟩
  · exact one_lt_count_of_distinct_origins (performances once) hj hi ne
  · exact one_lt_count_of_distinct_origins (choices unique) hx hy ne

/-- One interaction can leave two choices effective under a one-choice contract. -/
theorem single_batch_can_violate_uniqueness_within_frequency :
    let m : ActorAction Unit Unit Unit Bool :=
      ⟨fun _ _ => True, ⟨fun _ _ => False, fun _ _ _ => True⟩, fun _ _ => True, fun _ _ _ => True⟩
    let f : InteractionFrequency Unit Unit Unit :=
      ⟨fun _ _ => True, fun _ _ => some 1, fun _ => [()], fun _ _ _ => true⟩
    ImproperEnforcementOfSingleUniqueAction m () () ∧ ¬ ImproperControlOfInteractionFrequency f () () := by
  dsimp only
  refine ⟨⟨trivial, Or.inr ⟨trivial, false, true, by decide, trivial, trivial⟩⟩, ?_⟩
  apply bounded_interactions_exclude_frequency_error
  intro n eq
  have : 1 = n := Option.some.inj eq
  subst n
  decide

/-- Two recorded interactions supply two positions, but neither produced the
second choice under the supplied origin relation. -/
theorem unrelated_events_cannot_account_for_choices :
    ¬ DistinctInteractionOrigins (fun _ : Bool => True) [false, false] (fun choice _ event => choice = event) := by
  rintro ⟨index, attributed, _⟩
  let item : Subtype (fun _ : Bool => True) := ⟨true, trivial⟩
  have observed := attributed item
  have member := List.get_mem [false, false] (index item)
  change true = [false, false].get (index item) at observed
  change [false, false].get (index item) ∈ [false, false] at member
  rw [← observed] at member
  simp at member

end CWE
