import Vulnology.Theories.TransitionSystem

/-! A complete module graph and nonempty paths through actual references.
References are directed and only declared modules can supply endpoints. -/
namespace CWE.ModuleDependencies

structure Graph (Module : Type) where
  contains : Module → Prop
  references : Module → Module → Prop

def Graph.Edge (graph : Graph Module) (source : Module) (_ : Unit) (target : Module) : Prop :=
  graph.contains source ∧ graph.contains target ∧ graph.references source target

def Graph.CircularAt (graph : Graph Module) (root : Module) : Prop :=
  ∃ next rest, graph.Edge root () next ∧ TransitionSystem.Runs graph.Edge next rest root

theorem self_reference_is_circular {graph : Graph Module} {root : Module}
    (edge : graph.Edge root () root) : graph.CircularAt root :=
  ⟨root, [], edge, .nil root⟩

theorem increasing_rank_excludes_circularity {graph : Graph Module}
    (rank : Module → Nat)
    (increases : ∀ a event b, graph.Edge a event b → rank a < rank b)
    (root : Module) : ¬ graph.CircularAt root := by
  rintro ⟨next, rest, first, remaining⟩
  have becomesLarger : rank root < rank root :=
    TransitionSystem.invariant
      (safe := fun m => rank root < rank m)
      (fun a event b edge prior => Nat.lt_trans prior (increases a event b edge))
      (increases root () next first) remaining
  exact Nat.lt_irrefl _ becomesLarger

end CWE.ModuleDependencies
