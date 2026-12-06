namespace Vulnology.Core

/-- A weakness predicate paired with a kernel-proved decision procedure.
    Once proved once in the library, any typed external evidence `e` closes
    its proof directly without per-case proof scripts or JSON decoding inside the kernel. -/
class DecidableWeakness (Evidence : Type u) (P : Evidence → Prop) where
  check : Evidence → Bool
  sound : ∀ e, check e = true ↔ P e

theorem prove_decidable {Evidence : Type u} {P : Evidence → Prop}
    [inst : DecidableWeakness Evidence P] (e : Evidence) (h : inst.check e = true) : P e :=
  (inst.sound e).mp h

theorem refute_decidable {Evidence : Type u} {P : Evidence → Prop}
    [inst : DecidableWeakness Evidence P] (e : Evidence) (h : inst.check e = false) : ¬ P e := by
  intro hp
  have ht := (inst.sound e).mpr hp
  rw [h] at ht
  cases ht

/-- Direct kernel-checkable witness constructors (zero typeclass overhead for in-process kernel verification). -/
theorem of_check_true {E : Type} {P : E → Prop} {check : E → Bool}
    (sound : ∀ e, check e = true ↔ P e) (e : E) (h : check e = true) : P e :=
  (sound e).mp h

theorem of_check_false {E : Type} {P : E → Prop} {check : E → Bool}
    (sound : ∀ e, check e = true ↔ P e) (e : E) (h : check e = false) : ¬ P e := by
  intro hp
  have ht := (sound e).mpr hp
  rw [h] at ht
  cases ht

/-- A weakness established by an explicit external witness (e.g., reachable trace). -/
structure WitnessWeakness (Evidence Witness : Type) (P : Evidence → Prop) where
  verify : Evidence → Witness → Bool
  sound : ∀ e w, verify e w = true → P e

theorem prove_witness {Evidence Witness : Type} {P : Evidence → Prop}
    (spec : WitnessWeakness Evidence Witness P) (e : Evidence) (w : Witness)
    (h : spec.verify e w = true) : P e :=
  spec.sound e w h

/-- A parent-CWE lifting law: given a child weakness and any explicit semantic premise,
    derive the parent weakness. -/
structure ParentLift (Child Premise Parent : Prop) where
  lift : Child → Premise → Parent

end Vulnology.Core
