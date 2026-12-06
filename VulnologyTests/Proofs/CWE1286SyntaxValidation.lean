import Vulnology.CWE.CWE1286SyntaxValidation

namespace VulnologyTests.Proofs.CWE1286SyntaxValidation

theorem case_1286_syntax_property_for_20 : (
open CWE in ∀ {I T : Type} (p : SyntaxValidation I T) (i : I), ImproperSyntaxValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1286SyntaxValidation
