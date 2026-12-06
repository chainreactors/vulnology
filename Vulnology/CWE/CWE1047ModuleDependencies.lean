import Vulnology.Theories.TransitionSystem
import Vulnology.CWE.ModuleDependencies

namespace CWE

/-- At least one actual module reference leads, through zero or more further
references in the same graph, back to the identical declared module. -/
def ModulesWithCircularDependencies (graph : ModuleDependencies.Graph Module) : Prop :=
  ∃ root, graph.CircularAt root

theorem increasing_module_rank_excludes_1047 {graph : ModuleDependencies.Graph Module}
    (rank : Module → Nat)
    (increases : ∀ a event b, graph.Edge a event b → rank a < rank b) :
    ¬ ModulesWithCircularDependencies graph := by
  rintro ⟨root, cycle⟩
  exact ModuleDependencies.increasing_rank_excludes_circularity rank increases root cycle

end CWE
