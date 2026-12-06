import Vulnology.CWE.FiniteOutputLaw

namespace CWE.FiniteRandomness.Examples

def weighted : Law Nat := ⟨[(0, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 0)], by decide⟩

def uniform : Law Nat := ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], by decide⟩

theorem measures_disagree :
    InsufficientEntropy (.observed weighted) () (entropyRule .minEntropy 2) ∧
    ¬ InsufficientEntropy (.observed weighted) () (entropyRule .collisionEntropy 2) := by
  rw [entropy_iff, entropy_iff]
  decide +revert

theorem same_capacity :
    ¬ SmallSpaceOfRandomValues (.observed weighted) () (spaceRule 6) ∧
    ¬ SmallSpaceOfRandomValues (.observed uniform) () (spaceRule 6) ∧
    ¬ InsufficientEntropy (.observed uniform) () (entropyRule .minEntropy 2) := by
  rw [space_iff, space_iff, entropy_iff]
  decide +revert

def usage (relies consumes : Bool) (adequate : Law Nat → Prop) : RandomUse Unit (Law Nat) :=
  ⟨fun _ => relies = true, fun _ _ => consumes = true, fun _ => adequate⟩

theorem routine_shortfall :
    InsufficientEntropy (.observed weighted) () (entropyRule .minEntropy 2) ∧
    ¬ UseOfInsufficientlyRandomValues (.observed weighted) () (usage false true (fun _ => False)) :=
  ⟨measures_disagree.1, by simp [UseOfInsufficientlyRandomValues, usage]⟩

theorem unconsumed_space :
    SmallSpaceOfRandomValues (.observed uniform) () (spaceRule 7) ∧
    ¬ UseOfInsufficientlyRandomValues (.observed uniform) () (usage true false (fun _ => False)) :=
  ⟨(space_iff ..).mpr (by decide), by simp [UseOfInsufficientlyRandomValues, usage]⟩

theorem missing_reading (m : RandomScheme S L) (s : S) (r : EntropyRule L R T)
    (missing : ∀ d, m.applied s d → r.measure d = none) : ¬ InsufficientEntropy m s r := by
  rintro ⟨d, used, x, measured, _⟩
  rw [missing d used] at measured
  cases measured

end CWE.FiniteRandomness.Examples
