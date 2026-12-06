import Vulnology.CWE.InitializerInput

namespace CWE

def ExcessiveUseOfHardCodedLiteralsInInitialization (i : InitializerInput Site Value Symbol) : Prop :=
  i.fixedInCode = true ∧ i.form = .literal ∧ i.simpleInteger = false ∧ i.staticConstantElement = false

end CWE
