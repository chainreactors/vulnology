import Vulnology.CWE.HalsteadComplexity
import Vulnology.Theories.SourceBodyTokens

namespace CWE.Halstead.Source

abbrev Inventory := SourceBodyTokens.Inventory
abbrev Error := SourceBodyTokens.Error

def Inventory.bind (inventory : Inventory) (source : String) : Except Error (List Token) :=
  SourceBodyTokens.Inventory.bind inventory source

end CWE.Halstead.Source
