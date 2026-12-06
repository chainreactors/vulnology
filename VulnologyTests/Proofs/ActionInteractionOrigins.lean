import Vulnology.CWE.ActionInteractionOrigins

namespace VulnologyTests.Proofs.ActionInteractionOrigins

theorem case_837_distinct_counted_origins : (
open CWE in ∀ {A C O V E : Type} {m : ActorAction A C O V} {f : InteractionFrequency A C E} {a c} {performedBy : O → Nat → E → Prop} {selectedBy : V → Nat → E → Prop}, (m.feasible a c → f.feasible a c) → f.maximum a c = some 1 → (m.operations.onceOnly a c → DistinctInteractionOrigins (m.operations.performs a c) (f.countedEvents a c) performedBy) → (m.requiresUnique a c → DistinctInteractionOrigins (m.active a c) (f.countedEvents a c) selectedBy) → ImproperEnforcementOfSingleUniqueAction m a c → ImproperControlOfInteractionFrequency f a c
) :=
@CWE.singleAction_implies_interactionFrequency

theorem case_837_batch_choices_one_interaction : (
open CWE in let m : ActorAction Unit Unit Unit Bool :=
      ⟨fun _ _ => True, ⟨fun _ _ => False, fun _ _ _ => True⟩, fun _ _ => True, fun _ _ _ => True⟩
    let f : InteractionFrequency Unit Unit Unit :=
      ⟨fun _ _ => True, fun _ _ => some 1, fun _ => [()], fun _ _ _ => true⟩
    ImproperEnforcementOfSingleUniqueAction m () () ∧ ¬ ImproperControlOfInteractionFrequency f () ()
) :=
@CWE.single_batch_can_violate_uniqueness_within_frequency

theorem case_837_unrelated_interaction_origins : (
open CWE in ¬ DistinctInteractionOrigins (fun _ : Bool => True) [false, false] (fun choice _ event => choice = event)
) :=
CWE.unrelated_events_cannot_account_for_choices

end VulnologyTests.Proofs.ActionInteractionOrigins
