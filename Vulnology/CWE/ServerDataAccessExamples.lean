import Vulnology.CWE.CWE1060ServerDataAccess

namespace CWE.ServerDataAccess.Examples

open ServerDataAccess

def approval : Approval Nat Nat := ⟨1, [(10, .inefficient), (11, .efficient)], 2⟩

def sameSiteVisits : List (Dispatch Nat Nat Nat) :=
  [⟨1, 0, 10⟩, ⟨1, 1, 10⟩, ⟨1, 2, 10⟩, ⟨1, 3, 11⟩, ⟨2, 0, 10⟩]

def exactlyLimit : List (Dispatch Nat Nat Nat) := [⟨1, 0, 10⟩, ⟨1, 1, 11⟩, ⟨1, 2, 10⟩]
def outside : List (Dispatch Nat Nat Nat) := [⟨0, 0, 99⟩, ⟨1, 0, 11⟩]
def repeated : List (Dispatch Nat Nat Nat) := [⟨1, 0, 10⟩, ⟨1, 0, 11⟩]
def unknown : List (Dispatch Nat Nat Nat) := [⟨1, 0, 10⟩, ⟨1, 1, 99⟩]
def ambiguous : Approval Nat Nat := { approval with efficiency := (10, .inefficient) :: approval.efficiency }

end CWE.ServerDataAccess.Examples
