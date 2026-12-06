import Vulnology.CWE.CWE1052HardCodedInitializerLiteral

namespace VulnologyTests.Proofs.CWE1052HardCodedInitializerLiteral

theorem case_1052_literal : (
open CWE in ∀ i : InitializerInput Nat String Nat, ExcessiveUseOfHardCodedLiteralsInInitialization i ↔ i.fixedInCode = true ∧ i.form = .literal ∧ i.simpleInteger = false ∧ i.staticConstantElement = false
) :=
open CWE in fun _ => Iff.rfl

end VulnologyTests.Proofs.CWE1052HardCodedInitializerLiteral
