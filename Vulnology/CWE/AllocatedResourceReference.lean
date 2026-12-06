import Vulnology.CWE.ResourceLifetime

namespace CWE

/-- A reference is usable by the product's reclamation mechanism. The
"some" experiment restores that single reference in the same state; the
"none" experiment uses all the references actually available to the product. Retention concerns the
ability to reclaim the allocation, including before scheduled release. -/
structure ReferenceReclamation (Resource Moment Reference : Type) where
  history : ResourceHistory Resource Moment
  retentionRequired : Resource → Moment → Prop
  identifies : Reference → Resource → Prop
  maintained : Reference → Moment → Prop
  reclaimable : Resource → Moment → Option Reference → Prop

def MissingReferenceToActiveAllocatedResource (m : ReferenceReclamation R T H) (r : R) (t : T) : Prop :=
  m.history.inScope r t ∧ m.retentionRequired r t ∧
    (∃ allocated, m.history.before allocated t ∧ m.history.acquired r allocated) ∧
    (¬ ∃ released, m.history.AtOrBefore released t ∧ m.history.released r released) ∧
    ¬ m.reclaimable r t none ∧ ∃ h, m.identifies h r ∧ ¬ m.maintained h t ∧ m.reclaimable r t (some h)

theorem ReferenceReclamation.available_route (m : ReferenceReclamation R T H) (r : R) (t : T)
    (possible : m.reclaimable r t none) : ¬ MissingReferenceToActiveAllocatedResource m r t :=
  fun bad => bad.2.2.2.2.1 possible

theorem ReferenceReclamation.restoration_ineffective (m : ReferenceReclamation R T H) (r : R) (t : T)
    (blocked : ∀ h, m.identifies h r → ¬ m.maintained h t → ¬ m.reclaimable r t (some h)) :
    ¬ MissingReferenceToActiveAllocatedResource m r t := by
  rintro ⟨_, _, _, _, _, h, id, missing, possible⟩
  exact blocked h id missing possible

end CWE
