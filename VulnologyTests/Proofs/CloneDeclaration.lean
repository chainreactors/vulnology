import Vulnology.CWE.CloneDeclaration

namespace VulnologyTests.Proofs.CloneDeclaration

theorem case_491_creation_evidence : (
open CWE in ∀ {M E O : Type} {d : CloneDeclaration M} {c : CloneCreation M E O} {e o}, PublicCloneableMethodWithoutFinal d → c.invoked e = d.method → c.created e o → c.constructorRan e o = some false → c.expected e o = some false → d.possibleUnexpectedCreation c
) :=
@CWE.CloneDeclaration.witnessed_creation

end VulnologyTests.Proofs.CloneDeclaration
