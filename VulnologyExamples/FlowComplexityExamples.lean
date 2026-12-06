import Vulnology.Mod.LexicalNesting
import Vulnology.CWE.MccabeComplexity

namespace CWE.FlowComplexityExamples

open LexicalNesting (Region)
open ControlFlowGraph (Graph)

def nested : List (Region Nat) :=
  [⟨10, none, true⟩, ⟨11, some 10, false⟩, ⟨12, some 11, true⟩, ⟨13, some 12, true⟩]

def siblings : List (Region Nat) := [⟨20, none, true⟩, ⟨21, none, true⟩, ⟨22, some 20, false⟩]
def missingParent : List (Region Nat) := [⟨12, some 11, true⟩]
def duplicateRegion : List (Region Nat) := [⟨12, none, true⟩, ⟨12, some 12, true⟩]
def cyclicNesting : List (Region Nat) := [⟨10, some 11, true⟩, ⟨11, some 10, true⟩]

def linear : Graph Nat Nat := ⟨[(0, ⟨0, []⟩), (1, ⟨0, [10]⟩)], [⟨10, 0, 1⟩]⟩

def diamond : Graph Nat Nat :=
  ⟨[(0, ⟨0, []⟩), (1, ⟨0, [10]⟩), (2, ⟨0, [11]⟩), (3, ⟨0, [13, 11]⟩)],
    [⟨10, 0, 1⟩, ⟨11, 0, 2⟩, ⟨12, 1, 3⟩, ⟨13, 2, 3⟩]⟩

def parallel : Graph Nat Nat := { linear with arcs := ⟨11, 0, 1⟩ :: linear.arcs }
def loop : Graph Nat Nat := ⟨[(0, ⟨0, []⟩)], [⟨10, 0, 0⟩]⟩
def twoComponents : Graph Nat Nat := { linear with blocks := (2, ⟨2, []⟩) :: linear.blocks }
def duplicateArc : Graph Nat Nat := { linear with arcs := ⟨10, 0, 1⟩ :: linear.arcs }
def split : Graph Nat Nat := { linear with blocks := [(0, ⟨0, []⟩), (1, ⟨1, []⟩)] }
def fused : Graph Nat Nat := { linear with blocks := (2, ⟨0, []⟩) :: linear.blocks }
def missingBlock : Graph Nat Nat := { linear with arcs := ⟨11, 0, 2⟩ :: linear.arcs }
def unknownWalk : Graph Nat Nat := { linear with blocks := [(0, ⟨0, []⟩), (1, ⟨0, [11]⟩)] }
def emptyGraph : Graph Nat Nat := ⟨[], []⟩

end CWE.FlowComplexityExamples
