import Vulnology.CWE.VirtualMembersSource

namespace CWE.VirtualMembers.Examples

open DirectInheritance.Source

def observations : CppVirtualInventory :=
  ⟨"example", "cpp", "revision", [
    ⟨⟨1, "Root", false, []⟩, true, true, true⟩,
    ⟨⟨2, "Middle", false, [1]⟩, true, false, false⟩,
    ⟨⟨3, "Leaf", false, [2]⟩, true, true, false⟩,
    ⟨⟨4, "Plain", false, []⟩, false, false, false⟩,
    ⟨⟨5, "Derived", false, [4]⟩, true, false, false⟩]⟩

def missingTraits : Model Nat := ⟨⟨[1, 2], [(2, 1)]⟩, []⟩

def contradictory : Model Nat := ⟨⟨[1, 2], [(2, 1)]⟩, [(1, ⟨true, false, true⟩)]⟩

end CWE.VirtualMembers.Examples
