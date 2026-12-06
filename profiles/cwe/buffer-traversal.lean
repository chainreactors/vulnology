namespace CWE

/-- Length-controlled positions in one sequential operation. Positions and
stride use the same units as the intended buffer extent. -/
structure BufferTraversal where
  start : Int
  stride : Int
  length : Nat
  advancing : stride ≠ 0
  deriving DecidableEq

def BufferTraversal.position (traversal : BufferTraversal) (index : Nat) : Int :=
  traversal.start + (index : Int) * traversal.stride

end CWE
