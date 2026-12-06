import Vulnology.CWE.CloneDeclarationExposure

namespace CWE.CloneDeclaration.Examples

def openCopy : CloneDeclaration Nat := ⟨1,true,.publicAccess,false,true⟩
def closedCopy : CloneDeclaration Nat := {openCopy with ownerAllowsSubclass := false}
def observed : CloneCreation Nat Unit Unit := ⟨fun _ => 1,fun _ _ => True,fun _ _ => some true,fun _ _ => some true⟩
def allowed : ControlSphereExposure Unit Unit Unit Unit Unit := ⟨fun _ _ _ _ _ => True,fun _ _ _ _ _ => some true⟩

theorem open_declaration : PublicCloneableMethodWithoutFinal openCopy := by decide
theorem closed_class : PublicCloneableMethodWithoutFinal closedCopy ∧ ¬ closedCopy.overridablePublicClone :=
  ⟨by decide,closed_owner rfl⟩
theorem final_method : ¬ PublicCloneableMethodWithoutFinal {openCopy with methodFinal := true} := by decide
theorem protected_method : ¬ PublicCloneableMethodWithoutFinal {openCopy with visibility := .protectedAccess} := by decide
theorem same_name : ¬ PublicCloneableMethodWithoutFinal {openCopy with cloningEntry := false} := by decide
theorem ordinary_creation : PublicCloneableMethodWithoutFinal openCopy ∧ ¬ observed.unexpectedWithoutConstructor 1 () () :=
  ⟨open_declaration,CloneCreation.constructed_excludes rfl⟩
theorem intended_access : PublicCloneableMethodWithoutFinal openCopy ∧ ¬ ExposureOfResourceToWrongSphere
    (openCopy.exposure (fun _ => 1) (fun _ _ _ _ _ _ => True) allowed) () :=
  ⟨open_declaration,approved_actual_provision_excludes_668 (fun _ _ _ _ _ => rfl)⟩

end CWE.CloneDeclaration.Examples
