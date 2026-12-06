import Vulnology.CWE.PrngSeedBoundaries

namespace VulnologyTests.Proofs.PrngSeedBoundaries

theorem case_336_repeatable_trial_permitted : (
open CWE in SameSeedInPrng PrngSeeding.Examples.trial () ∧ ¬ IncorrectUsageOfPrngSeeds PrngSeeding.Examples.trial () PrngSeeding.Examples.permitted
) :=
⟨CWE.PrngSeeding.Examples.repeated_trial, CWE.PrngSeeding.Examples.permitted_trial⟩

theorem case_337_repeatable_trial_permitted : (
open CWE in PredictablePrngSeed PrngSeeding.Examples.trial () (.certainty (fun _ => ()) (fun _ => True)) ∧ ¬ IncorrectUsageOfPrngSeeds PrngSeeding.Examples.trial () PrngSeeding.Examples.permitted
) :=
⟨CWE.PrngSeeding.Examples.forecast_trial, CWE.PrngSeeding.Examples.permitted_trial⟩

theorem case_339_repeatable_trial_permitted : (
open CWE in SmallPrngSeedSpace PrngSeeding.Examples.trial () 2 ∧ ¬ IncorrectUsageOfPrngSeeds PrngSeeding.Examples.trial () PrngSeeding.Examples.permitted
) :=
⟨CWE.PrngSeeding.Examples.small_trial, CWE.PrngSeeding.Examples.permitted_trial⟩

theorem case_335_routine_output_boundary : (
open CWE in IncorrectUsageOfPrngSeeds PrngSeeding.Examples.trial () PrngSeeding.Examples.unmet ∧ ¬ UseOfInsufficientlyRandomValues (.observed ()) () (⟨fun _ => False, fun _ _ => True, fun _ _ => False⟩ : RandomUse Unit Unit)
) :=
CWE.PrngSeeding.Examples.routine_unmet

end VulnologyTests.Proofs.PrngSeedBoundaries
