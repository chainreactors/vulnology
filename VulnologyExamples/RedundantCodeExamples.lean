import Vulnology.CWE.RedundantCodeSource

namespace CWE.RedundantCode.Examples

def first : Fragment String String := ⟨"first", ["return", "1"]⟩
def copy : Fragment String String := ⟨"second", ["return", "1"]⟩
def changed : Fragment String String := ⟨"second", ["return", "2"]⟩
def emptyFirst : Fragment String String := ⟨"first", []⟩
def emptySecond : Fragment String String := ⟨"second", []⟩

end CWE.RedundantCode.Examples
