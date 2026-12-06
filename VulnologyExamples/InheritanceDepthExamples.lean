import Vulnology.CWE.InheritanceDepthSource

namespace CWE.DirectInheritance.Examples

/-- Class 4 has two immediate bases. Only one branch is two edges from a root. -/
def hierarchy : Hierarchy Nat :=
  ⟨[0, 1, 2, 3, 4], [(2, 0), (3, 1), (4, 2), (4, 1), (4, 2)]⟩

def cyclic : Hierarchy Nat := { hierarchy with inheritance := (0, 4) :: hierarchy.inheritance }

def unresolved : Hierarchy Nat := { hierarchy with inheritance := (4, 9) :: hierarchy.inheritance }

end CWE.DirectInheritance.Examples
