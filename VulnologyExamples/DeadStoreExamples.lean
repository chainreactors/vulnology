import Vulnology.CWE.DeadStoreSource

namespace CWE.DeadStore.Examples

open Source

def replaced : Inventory :=
  ⟨"witness-dead-stores-source/1", "example", "example", "f", 1, 9,
    [⟨2, [], [⟨2, 2⟩]⟩, ⟨4, [], [⟨4, 2⟩]⟩, ⟨6, [⟨6, 2⟩], []⟩],
    [⟨0, 4⟩, ⟨4, 6⟩, ⟨6, 8⟩, ⟨8, 1⟩], []⟩

def first : Certificate := ⟨2, 2, 2, [6]⟩

def selfRead : Inventory := { replaced with statements :=
  [⟨2, [], [⟨2, 2⟩]⟩, ⟨4, [⟨5, 2⟩], [⟨4, 2⟩]⟩, ⟨6, [⟨6, 2⟩], []⟩] }

def readBranch : Inventory := { replaced with edges :=
  [⟨0, 4⟩, ⟨4, 6⟩, ⟨4, 8⟩, ⟨6, 8⟩, ⟨8, 1⟩] }

def shadow : Inventory := { replaced with statements :=
  [⟨2, [], [⟨2, 2⟩]⟩, ⟨4, [⟨5, 3⟩], [⟨4, 3⟩]⟩, ⟨6, [], []⟩] }

def scopeExit : Inventory :=
  { replaced with
    statements := [⟨2, [], [⟨2, 2⟩]⟩]
    edges := [⟨0, 4⟩, ⟨4, 1⟩] }

-- A closed cycle has no value use even though no finite execution exits it.
def cycle : Inventory :=
  { scopeExit with
    statements := [⟨2, [], [⟨2, 2⟩]⟩, ⟨4, [], []⟩]
    edges := [⟨0, 4⟩, ⟨4, 6⟩, ⟨6, 6⟩] }

theorem selfRead_is_live : selfRead.execution.valueUsed 2 2 := by
  exact ⟨6, 6, [], by change SourceFlow.Edge.mk 4 6 ∈ selfRead.edges; decide,
    .nil 6, by change selfRead.reads 6 2; decide⟩

theorem branch_is_live : readBranch.execution.valueUsed 2 2 := by
  exact ⟨8, 8, [], by change SourceFlow.Edge.mk 4 8 ∈ readBranch.edges; decide,
    .nil 8, by change readBranch.reads 8 2; decide⟩

end CWE.DeadStore.Examples
