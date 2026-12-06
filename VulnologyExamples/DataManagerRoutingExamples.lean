import Vulnology.CWE.DataManagerRouting

namespace CWE.DataManagerRouting.Examples

def mixed : Routes Nat Nat := ⟨10, [(1,[20,10]), (2,[20,30])]⟩
def mediated : Routes Nat Nat := ⟨10, [(1,[10,20]), (2,[20,10,30])]⟩
def alternatives : Routes Nat Nat := ⟨10, [(1,[10]), (1,[20])]⟩

def active : Deployment Nat := ⟨(· = 10), (· = 10)⟩
def elsewhere : Deployment Nat := ⟨(· = 10), (· = 30)⟩

end CWE.DataManagerRouting.Examples
