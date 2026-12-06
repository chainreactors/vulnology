import Vulnology.CWE.CWE1125ExcessiveAttackSurface

namespace CWE.AttackSurface.Examples

open AttackSurface

def approval : Approval Nat := ⟨[(10, 1), (11, 3)], 3⟩
def external : List (Interface Nat Nat) := ⟨1, 10, .reachesBoundary⟩ :: [⟨2, 11, .reachesBoundary⟩]
def atLimit : List (Interface Nat Nat) := [⟨1, 11, .reachesBoundary⟩, ⟨2, 90, .internalOnly⟩, ⟨3, 90, .disabled⟩]
def unknown : List (Interface Nat Nat) := [⟨1, 10, .unknown⟩]
def unweighted : List (Interface Nat Nat) := [⟨1, 99, .reachesBoundary⟩]
def duplicate : List (Interface Nat Nat) := [⟨1, 10, .reachesBoundary⟩, ⟨1, 11, .disabled⟩]
def ambiguous : Approval Nat := { approval with weights := (10, 1) :: approval.weights }

end CWE.AttackSurface.Examples
