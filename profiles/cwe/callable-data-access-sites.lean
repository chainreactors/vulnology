namespace CWE.CallableDataAccess

/-- Resource identities are supplied by the interpretation of one callable.
File and data-manager identities belong to separate namespaces. -/
inductive Resource (Key : Type) where
  | manager (key : Key)
  | file (key : Key)
  deriving DecidableEq

abbrev Sites (Site Key : Type) := List (Site × Resource Key)

end CWE.CallableDataAccess
