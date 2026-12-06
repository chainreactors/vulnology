import Vulnology.CWE.HalsteadComplexity

namespace CWE.Halstead.Examples

/-- Two unique operators, two unique operands, six total occurrences. -/
def sample : List Token :=
  [⟨.operator, "+"⟩, ⟨.operand, "x"⟩, ⟨.operator, "+"⟩,
   ⟨.operand, "x"⟩, ⟨.operator, "-"⟩, ⟨.operand, "y"⟩]

def nonPowerVocabulary : List Token := ⟨.operand, "z"⟩ :: sample

def noOperands : List Token := [⟨.operator, "+"⟩, ⟨.operator, "-"⟩]

end CWE.Halstead.Examples
