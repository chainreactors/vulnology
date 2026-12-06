import Vulnology.CWE.InteractionWeaknesses

namespace VulnologyTests.Proofs.InteractionWeaknesses

theorem case_436_to_435 : (
open CWE in ∀ {C E B I S : Type} {m : InterpretingInteraction C E B I S} {c : C}, (∀ l r, m.integrates c l r → m.independentlyCorrect c l ∧ m.independentlyCorrect c r) → InterpretationConflict m c → ImproperInteraction m.toComponentInteraction c
) :=
CWE.conflict_implies_435_of_independent_correctness

end VulnologyTests.Proofs.InteractionWeaknesses
