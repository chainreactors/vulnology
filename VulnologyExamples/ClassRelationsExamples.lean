import Vulnology.CWE.ClassRelationsSource

namespace CWE.ClassRelations.Examples

def hierarchy : DirectInheritance.Hierarchy Nat := ⟨[0, 1, 2, 3], [(1, 0), (2, 1)]⟩
def incomplete : DirectInheritance.Hierarchy Nat := ⟨[0, 1], [(1, 9)]⟩
def direct : Reference Nat Nat := ⟨0, 1, 10⟩
def indirect : Reference Nat Nat := ⟨0, 2, 11⟩
def unrelated : Reference Nat Nat := ⟨0, 3, 12⟩
def reversed : Reference Nat Nat := ⟨1, 0, 13⟩
def self : Reference Nat Nat := ⟨0, 0, 14⟩
def absent : Reference Nat Nat := ⟨0, 9, 15⟩
def cross : DataMemberAccess Nat Nat Nat Nat := ⟨0, 1, 10, 20, 30⟩
def own : DataMemberAccess Nat Nat Nat Nat := ⟨0, 0, 10, 20, 30⟩

end CWE.ClassRelations.Examples
