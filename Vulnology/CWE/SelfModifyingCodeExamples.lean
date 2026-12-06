import Vulnology.CWE.CWE1123SelfModifyingCode

namespace CWE.SelfModifyingCode.Examples

open SelfModifyingCode

abbrev Event := Observation Nat Nat Nat

def approval : Approval Nat := ⟨1, 1⟩

def first : Event := ⟨0, 1, 1, 10, 11, .publishedExecutableCode⟩
def second : Event := ⟨1, 1, 1, 11, 12, .publishedExecutableCode⟩
def external : Event := ⟨2, 2, 1, 12, 13, .publishedExecutableCode⟩
def other : Event := ⟨3, 1, 2, 30, 31, .publishedExecutableCode⟩
def noOp : Event := ⟨4, 1, 1, 13, 13, .publishedExecutableCode⟩
def staged : Event := ⟨5, 1, 1, 13, 15, .staged⟩
def dataOnly : Event := ⟨6, 1, 1, 13, 14, .publishedData⟩
def rejected : Event := ⟨7, 1, 1, 13, 16, .rejected⟩

end CWE.SelfModifyingCode.Examples
