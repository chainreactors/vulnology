import Vulnology.CWE.CWE799InteractionFrequency

namespace VulnologyTests.Proofs.CWE799InteractionFrequency

theorem case_799_finite_history : (
CWE.ImproperControlOfInteractionFrequency (⟨fun _ _ => True, fun _ _ => some 0, fun _ => [()], fun _ _ _ => true⟩ : CWE.InteractionFrequency Unit Unit Unit) () ()
) :=
by exact ⟨trivial, 0, rfl, by decide⟩

theorem case_799_missing_policy : (
¬ CWE.ImproperControlOfInteractionFrequency (⟨fun _ _ => True, fun _ _ => none, fun _ => [()], fun _ _ _ => true⟩ : CWE.InteractionFrequency Unit Unit Unit) () ()
) :=
by rintro ⟨_, limit, found, _⟩; cases found

theorem case_799_bounded_interactions : (
open CWE in ∀ {A C E : Type} {m : InteractionFrequency A C E} {a c}, (∀ limit, m.maximum a c = some limit → m.count a c ≤ limit) → ¬ ImproperControlOfInteractionFrequency m a c
) :=
@CWE.bounded_interactions_exclude_frequency_error

end VulnologyTests.Proofs.CWE799InteractionFrequency
