import Vulnology.CWE.MixedTrustStructure
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.MixedTrust
open DataOrigin

/-- Project the actual structure as a particular in-scope resource at a reached
state. The approved control invariant requires its fields to share a trust level. -/
theorem loss_of_separation {F O S E R : Type} (trusted : Item F O → Bool) (members : List (Item F O))
    (p : ResourceProtocol S E R) (initial here : S) (trace : List E) (structureId : R)
    (executed : TransitionSystem.Runs p.step initial trace here) (scope : p.inScope here structureId)
    (separated : p.controlled here structureId → ∀ x ∈ members, ∀ y ∈ members, trusted x = trusted y)
    (mixed : TrustBoundaryViolation trusted members) : ImproperResourceControl p initial := by
  obtain ⟨⟨x, mx, tx⟩, ⟨y, my, ty⟩⟩ := mixed
  refine ⟨trace, here, executed, fun safe => ?_⟩
  have equal := separated (safe structureId scope) x mx y my
  simp [tx, ty] at equal

theorem other_control :
    ∃ (members : List (Item Nat Bool)) (p : ResourceProtocol Unit Unit Unit),
      TrustBoundaryViolation (·.origin) members ∧ ¬ ImproperResourceControl p () := by
  refine ⟨[⟨0, true⟩, ⟨1, false⟩], ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩, by decide, ?_⟩
  rintro ⟨_, _, _, lost⟩
  exact lost (fun _ _ => trivial)

end CWE.MixedTrust
