import Vulnology.CWE.ConcreteBasesSource

namespace CWE.DirectInheritance.ConcreteExamples

def classified : ClassifiedHierarchy Nat :=
  ⟨⟨[0, 1, 2, 3, 4], [(3, 0), (3, 1), (3, 2), (4, 3)]⟩,
    [(0, .abstract), (1, .concrete), (2, .concrete), (3, .abstract), (4, .concrete)]⟩

def unknownAbstract : ClassifiedHierarchy Nat :=
  { classified with classifications := classified.classifications.filter (fun row => row.1 != 0) }

def ambiguousSecond : ClassifiedHierarchy Nat :=
  { classified with classifications := (2, .concrete) :: classified.classifications }

end CWE.DirectInheritance.ConcreteExamples
