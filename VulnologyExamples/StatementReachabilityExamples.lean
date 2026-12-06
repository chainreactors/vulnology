import Vulnology.CWE.StatementReachabilitySource

namespace CWE.StatementReachability.Examples

open Source

def complete : Inventory :=
  ⟨"witness-statement-reachability-source/1", "example", "example", "f", 1, 8,
    [2, 3], [0, 1, 4], [⟨0, 4⟩, ⟨4, 1⟩, ⟨5, 1⟩]⟩

def omittedReachable : Inventory := { complete with reached_blocks := [0, 1] }

def noEntry : Inventory := { complete with reached_blocks := [1] }

end CWE.StatementReachability.Examples
