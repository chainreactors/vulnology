import Vulnology.CWE.CWE1043NonprimitiveAggregateMembers
import Vulnology.CWE.CWE1048OutwardCallableReferences
import Vulnology.CWE.CWE1086ExcessiveChildClasses
import Vulnology.CWE.CWE1089LargeTableIndices

namespace CWE.StructuralCardinalityExamples

def aggregate : AggregateMembers.Inventory Nat Nat :=
  ⟨true, [(0, 10), (1, 10), (2, 20)], [(10, .nonPrimitive), (20, .primitive)]⟩

def unusedAggregate : AggregateMembers.Inventory Nat Nat := { aggregate with used := false }

def unclassifiedAggregate : AggregateMembers.Inventory Nat Nat :=
  { aggregate with fields := (3, 30) :: aggregate.fields }

def reclassifiedAggregate : AggregateMembers.Inventory Nat Nat :=
  { aggregate with classifications := (10, .primitive) :: aggregate.classifications }

def references : OutwardReferences.Inventory Nat Nat :=
  ⟨0, [(0, .application 1), (1, .application 1), (2, .application 2),
    (3, .application 2), (4, .other)], [0, 1, 2, 2, 3, 4]⟩

def unresolvedReference : OutwardReferences.Inventory Nat Nat :=
  { references with references := 5 :: references.references }

def ambiguousContext : OutwardReferences.Inventory Nat Nat :=
  { references with objects := (0, .application 2) :: references.objects }

def hierarchy : DirectInheritance.Hierarchy Nat :=
  ⟨[0, 3, 1, 2, 4], [(1, 0), (1, 0), (1, 3), (2, 0), (4, 1)]⟩

def cyclicHierarchy : DirectInheritance.Hierarchy Nat :=
  { hierarchy with inheritance := (0, 4) :: hierarchy.inheritance }

def unresolvedHierarchy : DirectInheritance.Hierarchy Nat :=
  { hierarchy with inheritance := (5, 0) :: hierarchy.inheritance }

def thresholds : TableIndices.ApprovedThresholds := ⟨100, 2⟩

def table : TableIndices.Snapshot Nat := ⟨true, some 100, [10, 11, 12]⟩

def smallTable : TableIndices.Snapshot Nat := { table with observedRows := some 99 }

def unusedTable : TableIndices.Snapshot Nat := { table with used := false }

def atIndexLimit : TableIndices.Snapshot Nat := { table with indices := [10, 11] }

def missingRowCount : TableIndices.Snapshot Nat := { table with observedRows := none }

def duplicateIndex : TableIndices.Snapshot Nat := { table with indices := 11 :: table.indices }

end CWE.StructuralCardinalityExamples
