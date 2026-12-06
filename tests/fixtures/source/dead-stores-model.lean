namespace SourceDeadStores

open CWE.Material

def inventory : CWE.DeadStore.Source.Inventory := material% GroundedSource.snippet1

def execution := inventory.execution

end SourceDeadStores
