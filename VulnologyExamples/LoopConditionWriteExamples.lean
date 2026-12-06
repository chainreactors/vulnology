import Vulnology.CWE.CWE1095LoopConditionWrite

namespace CWE.LoopConditionWrite.Examples

-- The storage identity is independent of the spelling and access location.
def sameBinding : Loop Nat Nat := ⟨0, [⟨1, 5⟩], [⟨2, 5⟩]⟩
def shadowed : Loop Nat Nat := ⟨0, [⟨1, 5⟩], [⟨2, 6⟩]⟩
def readOnly : Loop Nat Nat := ⟨0, [⟨1, 5⟩], []⟩
def separateWriter : Loop Nat Nat := ⟨3, [⟨4, 8⟩], [⟨5, 5⟩]⟩
def oneOfSeveral : Loop Nat Nat := ⟨0, [⟨1, 5⟩, ⟨2, 6⟩], [⟨3, 6⟩]⟩

end CWE.LoopConditionWrite.Examples
