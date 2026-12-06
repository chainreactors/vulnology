import Vulnology.CWE.PrngSeedContracts

namespace CWE.PrngSeeding.Examples

/-- A repeatable trial with one generator and one seed. The approved
simulation contract permits repetition; a separate custody duty may fail. -/
def trial := fromSelector (fun _ : Bool => false)

def permitted : SeedDiscipline Unit Unit := .single (fun _ => True) (fun _ => True)
def unmet : SeedDiscipline Unit Unit := .single (fun _ => True) (fun _ => False)

theorem repeated_trial : SameSeedInPrng trial () :=
  (fixed_selector _).mpr ⟨false, fun _ => rfl⟩

theorem forecast_trial : PredictablePrngSeed trial () (.certainty (fun _ => ()) (fun _ => True)) :=
  (certain_selector ..).mpr ⟨fun _ => false, trivial, fun _ => rfl⟩

theorem small_trial : SmallPrngSeedSpace trial () 2 := by
  refine ⟨⟨false, false, rfl⟩, ⟨[false], by decide, ?_⟩, Nat.lt_succ_self 1⟩
  intro v
  constructor
  · intro mem
    exact ⟨false, (List.mem_singleton.mp mem).symm⟩
  · rintro ⟨_, rfl⟩
    simp [trial, fromSelector]

theorem permitted_trial : ¬ IncorrectUsageOfPrngSeeds trial () permitted := by
  simp [permitted, SeedDiscipline.single_iff]

theorem routine_unmet : IncorrectUsageOfPrngSeeds trial () unmet ∧
    ¬ UseOfInsufficientlyRandomValues (.observed ()) () (⟨fun _ => False, fun _ _ => True,
      fun _ _ => False⟩ : RandomUse Unit Unit) := by
  constructor
  · exact ⟨trivial, (), trivial, id⟩
  · simp [UseOfInsufficientlyRandomValues]

end CWE.PrngSeeding.Examples
