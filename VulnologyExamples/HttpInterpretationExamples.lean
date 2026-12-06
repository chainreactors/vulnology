import Vulnology.CWE.HttpInterpretation

namespace CWE.HTTPInterpretation.Examples

inductive View where | refused | interpreted (value : Nat) deriving DecidableEq

def comparison : Pair View := ⟨.request,true,true,some (.interpreted 1),some (.interpreted 2)⟩

theorem scope_and_views : comparison.weakness ∧ ({comparison with direction := .response}).weakness ∧
    ({comparison with first := some View.refused}).weakness ∧ ¬ ({comparison with exceptional := false}).weakness ∧
    ¬ ({comparison with onPath := false}).weakness ∧ ¬ ({comparison with first := comparison.last}).weakness ∧
    ¬ ({comparison with last := none}).weakness := by decide

theorem no_action (extra : InterpretingInteraction Unit Node B Unit View)
    (absent : ∀ a b input x y op, ¬ extra.actsOnPerception () a b input x y op) :
    InconsistentInterpretationOfHTTPMessages comparison.route (comparison.bind extra) () () ∧
    ¬ InterpretationConflict (comparison.bind extra) () :=
  ⟨(comparison.weakness_iff extra).mpr scope_and_views.1,no_perception_based_action_excludes_436 absent⟩

theorem retained_messages : destinationOnly [1] [1,2] ∧ ¬ destinationOnly [1,2] [2,1] := by
  unfold destinationOnly
  decide

end CWE.HTTPInterpretation.Examples
