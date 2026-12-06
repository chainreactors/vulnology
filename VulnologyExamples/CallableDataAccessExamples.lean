import Vulnology.CWE.CallableDataAccess

namespace CWE.CallableDataAccess.Examples

def mixed : Option (Sites Nat Nat) :=
  some [(12, .manager 0), (20, .manager 0), (31, .manager 1), (45, .file 0), (52, .file 0)]

def empty : Option (Sites Nat Nat) := some []
def absent : Option (Sites Nat Nat) := none
def duplicate : Option (Sites Nat Nat) := some [(12, .manager 0), (12, .file 0)]

end CWE.CallableDataAccess.Examples
