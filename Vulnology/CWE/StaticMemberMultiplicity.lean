import Vulnology.CWE.CWE1042StaticMemberOutsideSingleton

namespace CWE.SingletonClass

theorem twoSites_iff {sites : List Nat} :
    twoSites sites = true ↔ ∃ a ∈ sites, ∃ b ∈ sites, a ≠ b := DistinctValues.correct

/-- For a mutable static field with insufficient observed sites there are two
compatible policies. One permits just the observed actions, the other permits
additional ones. They give opposite answers even on this same field. -/
theorem insufficient_underdetermines (f : MemberField Nat) (sites : List Nat)
    (eligible : f.mutableStatic = true) (few : twoSites sites = false) :
    ∃ yes no : Nat → Nat → Prop,
      (∀ s ∈ sites, yes s f.owner ∧ no s f.owner) ∧
      StaticMemberDataElementOutsideOfSingleton f yes ∧ ¬ StaticMemberDataElementOutsideOfSingleton f no := by
  refine ⟨fun _ _ => True, fun s owner => owner = f.owner ∧ s ∈ sites, fun _ h => ⟨trivial, rfl, h⟩,
    ⟨eligible, not_of_two (first := 0) (second := 1) trivial trivial (by decide)⟩, ?_⟩
  intro violation
  obtain ⟨a, b, ha, hb, different⟩ := not_singleton_iff.mp violation.2
  have repeated := twoSites_iff.mpr ⟨a, ha.2, b, hb.2, different⟩
  simp [few] at repeated

end CWE.SingletonClass
