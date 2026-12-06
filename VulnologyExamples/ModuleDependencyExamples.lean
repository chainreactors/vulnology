import Vulnology.CWE.ModuleDependencyManifest

namespace CWE.ModuleDependencyExamples
open ModuleDependencyManifest

def ordered : Manifest Bool := ⟨[false, true], [(false, true)]⟩
def circular : Manifest Bool := ⟨[false, true], [(false, true), (true, false)]⟩
def selfReference : Manifest Bool := ⟨[false], [(false, false)]⟩
def noReferences : Manifest Bool := ⟨[false, true], []⟩
def undeclared : Manifest Bool := ⟨[false], [(false, true)]⟩

def rank (m : Bool) : Nat := if m then 1 else 0

theorem ordered_complete : Complete ordered := by
  intro a b edge
  cases a <;> cases b <;> simp_all [ordered]

theorem circular_complete : Complete circular := by
  intro a b edge
  cases a <;> cases b <;> simp_all [circular]

theorem ordered_acyclic : ¬ ModulesWithCircularDependencies (graph ordered) := by
  apply increasing_module_rank_excludes_1047 rank
  intro a event b edge
  cases a <;> cases b <;> simp_all [ModuleDependencies.Graph.Edge, graph, ordered, rank]

theorem circular_dep : ModulesWithCircularDependencies (graph circular) := by
  refine ⟨false, true, [()], ?_, .cons ?_ (.nil false)⟩ <;>
    simp [ModuleDependencies.Graph.Edge, graph, circular]

theorem self_dep : ModulesWithCircularDependencies (graph selfReference) :=
  ⟨false, ModuleDependencies.self_reference_is_circular
    (by simp [ModuleDependencies.Graph.Edge, graph, selfReference])⟩

theorem empty_paths_are_not_circular : ¬ ModulesWithCircularDependencies (graph noReferences) := by
  rintro ⟨root, next, rest, edge, _⟩
  simpa [ModuleDependencies.Graph.Edge, graph, noReferences] using edge

theorem undeclared_endpoint_rejected : ¬ Complete undeclared := by
  intro complete
  have endpoint := (complete false true (by decide)).2
  exact (by decide : ¬ true ∈ undeclared.modules) endpoint

end CWE.ModuleDependencyExamples
