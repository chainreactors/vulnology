import VulnologyExamples.CloneDeclarationExamples

namespace VulnologyTests.Proofs.CloneDeclarationExamples

theorem case_491_public_clone : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in PublicCloneableMethodWithoutFinal openCopy
) :=
CWE.CloneDeclaration.Examples.open_declaration

theorem case_491_closed_class : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in PublicCloneableMethodWithoutFinal closedCopy ∧ ¬ closedCopy.overridablePublicClone
) :=
CWE.CloneDeclaration.Examples.closed_class

theorem case_491_final_method : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in ¬ PublicCloneableMethodWithoutFinal {openCopy with methodFinal := true}
) :=
CWE.CloneDeclaration.Examples.final_method

theorem case_491_protected_method : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in ¬ PublicCloneableMethodWithoutFinal {openCopy with visibility := .protectedAccess}
) :=
CWE.CloneDeclaration.Examples.protected_method

theorem case_491_ordinary_method : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in ¬ PublicCloneableMethodWithoutFinal {openCopy with cloningEntry := false}
) :=
CWE.CloneDeclaration.Examples.same_name

theorem case_491_constructor_observed : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in PublicCloneableMethodWithoutFinal openCopy ∧ ¬ observed.unexpectedWithoutConstructor 1 () ()
) :=
CWE.CloneDeclaration.Examples.ordinary_creation

theorem case_491_without_668 : (
open CWE CWE.CloneDeclaration CWE.CloneDeclaration.Examples in PublicCloneableMethodWithoutFinal openCopy ∧ ¬ ExposureOfResourceToWrongSphere (openCopy.exposure (fun _ => 1) (fun _ _ _ _ _ _ => True) allowed) ()
) :=
CWE.CloneDeclaration.Examples.intended_access

end VulnologyTests.Proofs.CloneDeclarationExamples
