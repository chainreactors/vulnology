import Vulnology.Theories.Material

namespace CWE.Encapsulation

inductive Visibility where
  | publicAccess | protectedAccess | privateAccess
  deriving DecidableEq, Lean.FromJson

end CWE.Encapsulation
