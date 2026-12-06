import Vulnology.CWE.CWE1177UseOfProhibitedCode

namespace CWE.ProhibitedCode.Examples

open ProhibitedCode

inductive Code where
  | function (identity : Nat)
  | library (identity revision : Nat)
  | component (identity revision : Nat)
  deriving DecidableEq

abbrev Event := Use Nat Nat Code

def policy : Policy Nat Code := ⟨1, [(.function 50, .prohibited), (.library 50 1, .prohibited),
  (.library 50 2, .permitted), (.component 50 1, .permitted)]⟩

def prohibitedFunction : Event := ⟨1, 0, .function 50⟩
def prohibitedLibrary : Event := ⟨1, 1, .library 50 1⟩
def otherRevision : Event := ⟨1, 2, .library 50 2⟩
def otherKind : Event := ⟨1, 3, .component 50 1⟩
def otherScope : Event := ⟨2, 4, .function 50⟩
def unclassified : Event := ⟨1, 5, .component 51 1⟩
def conflict : Policy Nat Code := { policy with rules := (.function 50, .permitted) :: policy.rules }

end CWE.ProhibitedCode.Examples
