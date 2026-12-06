namespace SourceLoopCondition

open CWE.Material

def inventory : CWE.LoopConditionWrite.Source.Inventory := material% GroundedSource.snippet1

def loops := inventory.resolved

end SourceLoopCondition
