import VulnologyExamples.HttpInterpretationExamples

namespace VulnologyTests.Proofs.HttpInterpretationExamples

theorem case_444_different_relevant_views : (
open CWE CWE.HTTPInterpretation CWE.HTTPInterpretation.Examples in comparison.weakness ∧ ({comparison with direction := .response}).weakness ∧ ({comparison with first := some View.refused}).weakness ∧ ¬ ({comparison with exceptional := false}).weakness ∧ ¬ ({comparison with onPath := false}).weakness ∧ ¬ ({comparison with first := comparison.last}).weakness ∧ ¬ ({comparison with last := none}).weakness
) :=
CWE.HTTPInterpretation.Examples.scope_and_views

theorem case_444_no_causal_action : (
open CWE CWE.HTTPInterpretation CWE.HTTPInterpretation.Examples in ∀ {B : Type} (extra : InterpretingInteraction Unit Node B Unit View), (∀ a b input x y op, ¬ extra.actsOnPerception () a b input x y op) → InconsistentInterpretationOfHTTPMessages comparison.route (comparison.bind extra) () () ∧ ¬ InterpretationConflict (comparison.bind extra) ()
) :=
@CWE.HTTPInterpretation.Examples.no_action

theorem case_444_destination_sequence : (
open CWE CWE.HTTPInterpretation CWE.HTTPInterpretation.Examples in destinationOnly [1] [1,2] ∧ ¬ destinationOnly [1,2] [2,1]
) :=
CWE.HTTPInterpretation.Examples.retained_messages

end VulnologyTests.Proofs.HttpInterpretationExamples
